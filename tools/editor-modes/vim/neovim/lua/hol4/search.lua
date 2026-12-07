-- Theorem search through `$/hol/search`: a live Snacks or Telescope picker, or
-- with neither a prompt and then `vim.ui.select`, which can't update as you
-- type.
local M = {}

---@alias hol4.SearchMode 'name'|'term'

---@class hol4.Query
---@field mode hol4.SearchMode
---@field limit integer
---@field title string
---@field origin? integer window the search was started from

-- Split the prompt into the server's selectors, which narrow each other.
-- `'thy'` picks a theory, and ``` ``term`` ``` a term pattern, by either
-- mode. By name, each other word is a fragment of the name; by term, `"name"`
-- is, and whatever else is left over is one term pattern. An unclosed quote
-- is closed at the end, so results show up while typing it.
---@param input string
---@param mode hol4.SearchMode
---@return string[]
local function selectors(input, mode)
  local sels, rest = {}, {}
  local i = 1
  while i <= #input do
    local c = input:sub(i, i)
    -- Only at the start of a word, so a primed variable (x') stays part of a
    -- term
    local word_start = i == 1 or input:sub(i - 1, i - 1):match('%s')
    if input:sub(i, i + 1) == '``' then
      local j = input:find('``', i + 2, true) or #input + 1
      local body = vim.trim(input:sub(i + 2, j - 1))
      if body ~= '' then table.insert(sels, body) end
      i = j + 2
    elseif (c == "'" or c == '"') and word_start then
      local j = input:find(c, i + 1, true) or #input + 1
      local body = input:sub(i + 1, j - 1)
      if body ~= '' then table.insert(sels, c .. body .. c) end
      i = j + 1
    elseif mode == 'name' and c:match('%S') then
      local j = (input:find('%s', i) or #input + 1) - 1
      table.insert(sels, '"' .. input:sub(i, j) .. '"')
      i = j + 1
    else
      table.insert(rest, c)
      i = i + 1
    end
  end
  local term = vim.trim(table.concat(rest))
  if term ~= '' then table.insert(sels, term) end
  return sels
end

M._selectors = selectors

---@class hol4.SearchHit
---@field theory string
---@field name string
---@field class string
---@field statement string statement on one line, for a picker row
---@field pretty string statement as the server laid it out, for the preview
---@field file? string where it was proved, when the theory recorded it
---@field line? integer 1-based
---@field reference? string how to write it in the script searched from
---@field later boolean proved further down that same script
---@field masked_by? string the theory the bare name means there instead
---@field also_in string[] other theories in scope binding that name

---@param h table a `$/hol/search` result
---@return hol4.SearchHit
local function hit(h)
  local stmt = vim.trim(h.statement or '')
  return {
    theory = h.theory,
    name = h.name,
    class = h.class,
    -- What the server worked out about writing this one into the
    -- script the search came from.  Absent when it was not told where
    -- the search came from, which is what `reference' falls back for.
    reference = h.reference,
    later = h.later or false,
    masked_by = h.maskedBy,
    also_in = h.alsoIn or {},
    -- A picker row is one line, so the row's copy is flattened ...
    statement = stmt:gsub('%s*\n%s*', ' '),
    -- ... and the preview's is not.  The server runs HOL's printer
    -- over each statement and breaks the lines itself, at the width
    -- we asked for; flattening it everywhere threw that away, and the
    -- preview is the one place with room to show it.
    pretty = stmt,
    file = h.uri and vim.uri_to_fname(h.uri) or nil,
    line = h.line,
  }
end

M._hit = hit

--- How wide to have the server break the statements.
---
--- The preview is where a statement is read in full, and in both
--- pickers' default layouts that is about half the editor; `select`
--- has no preview and shows the flattened line, where the width does
--- not matter.  Never below 20, which the server would refuse and
--- answer at its own width instead.
---@return integer
local function width()
  local opt = require('hol4').opts.search.width
  return math.max(20, opt or math.floor(vim.o.columns / 2) - 6)
end

M._width = width

--- The theory a script builds, from its name: `listScript.lua` is not
--- one, `listScript.sml` makes `list`.
---@param buf integer
---@return string?
local function script_theory(buf)
  local name = vim.api.nvim_buf_get_name(buf)
  return name ~= ''
      and vim.fn.fnamemodify(name, ':t'):match('^(.+)Script%.sml$')
    or nil
end

--- How to write a hit in the script that WIN is showing.
---
--- The server's `reference` when it sent one: only the server knows
--- what that script's `Ancestors` line already opened, and so whether
--- the bare name reaches this theorem rather than another ancestor's
--- of the same name.
---
--- Falling back on the file name: `arithmeticTheory.ADD_COMM`, or the
--- bare name for a theorem that script is itself proving, where there
--- is no `arithmeticTheory` structure yet and the qualified form is
--- the one that will not compile. Qualifying is otherwise the safe
--- direction: it wants the theory on the load path, not an `open`.
---@param h hol4.SearchHit
---@param win? integer the window the search was started from
---@return string
local function reference(h, win)
  if h.reference then return h.reference end
  local own = win
    and vim.api.nvim_win_is_valid(win)
    and script_theory(vim.api.nvim_win_get_buf(win))
  if own and own == h.theory then return h.name end
  return (h.theory or '') .. 'Theory.' .. h.name
end

M._reference = reference

--- What writing a hit into the script searched from would run into.
--- Empty when there is nothing to say: the server sends a flag only
--- when it holds.
---@param h hol4.SearchHit
---@return string[]
local function flags(h)
  local out = {}
  if h.later then
    out[#out + 1] =
      'proved further down this file: a build has not reached it here'
  end
  if h.masked_by then
    -- `foo's', not `fooTheory's': the masker is often the script
    -- itself, where there is no such structure to name.
    out[#out + 1] = 'bare '
      .. h.name
      .. ' here is '
      .. h.masked_by
      .. "'s, not this one"
  elseif h.also_in and #h.also_in > 0 then
    local thys = {}
    for i, t in ipairs(h.also_in) do
      thys[i] = t .. 'Theory'
    end
    out[#out + 1] = h.name .. ' is also in ' .. table.concat(thys, ', ')
  end
  return out
end

M._flags = flags

--- Say that TEXT was VERBed, and what the server raised about writing
--- it there.  The warning rides along with the confirmation rather
--- than replacing it: the name did go in, and what is wrong with it
--- there is what a reader has to know before typing on.
---@param verb string
---@param text string
---@param h hol4.SearchHit
local function say(verb, text, h)
  local fs = flags(h)
  if #fs == 0 then
    vim.notify('hol4: ' .. verb .. ' ' .. text)
  else
    vim.notify(
      'hol4: ' .. verb .. ' ' .. text .. ' -- ' .. table.concat(fs, '; '),
      vim.log.levels.WARN
    )
  end
end

--- Put a hit's name where the next command can use it: the unnamed
--- register always, and the clipboard when there is one to write to.
---@param h hol4.SearchHit
---@param win? integer
local function copy_name(h, win)
  local text = reference(h, win)
  vim.fn.setreg('"', text)
  -- Guarded: without a provider, writing `+` is an error rather than
  -- a no-op, and the unnamed register has already taken the name.
  if vim.fn.has('clipboard') == 1 then vim.fn.setreg('+', text) end
  say('copied', text, h)
end

--- Write a hit's name into the window the search was started from, at
--- that window's own cursor.
---
--- Through the window, not the buffer: a picker takes the cursor with
--- it, and the position a user means is the one they left behind. The
--- picker's own window is gone by the time this runs -- both pickers
--- close before an action that edits -- so the window is the one
--- captured when the search was opened, and it may since have been
--- closed.
---@param h hol4.SearchHit
---@param win? integer
local function insert_name(h, win)
  if not (win and vim.api.nvim_win_is_valid(win)) then
    vim.notify('hol4: no window to insert into', vim.log.levels.WARN)
    return
  end
  local text = reference(h, win)
  vim.api.nvim_win_call(win, function()
    -- `nvim_put' with no newline puts the text at the cursor and
    -- leaves the cursor on its last character, which is where typing
    -- should carry on from.
    vim.api.nvim_put({ text }, 'c', true, true)
  end)
  vim.api.nvim_set_current_win(win)
  say('inserted', text, h)
end

M._insert_name = insert_name
M._copy_name = copy_name

--- Where a search made from WIN is going, as request fields.
---
--- The script and the cursor the insert key would write at: the server
--- reads that script's `Ancestors` line to work out how each name has
--- to be written there, and its position to see which of its own
--- theorems are still below the cursor.
---
--- Empty for a window that is gone or holds no file -- there is no
--- script to write into, and a hit is then described the way it has to
--- be when nothing about the destination is known.
---@param win? integer
---@return table
local function origin_params(win)
  if not (win and vim.api.nvim_win_is_valid(win)) then return {} end
  local buf = vim.api.nvim_win_get_buf(win)
  local name = vim.api.nvim_buf_get_name(buf)
  if name == '' then return {} end
  -- `nvim_win_get_cursor` is 1-based by line and 0-based by byte
  -- column; an LSP position is 0-based by line, and the server reads
  -- the column in bytes, which is what the cursor already is.
  local row, col = unpack(vim.api.nvim_win_get_cursor(win))
  return {
    textDocument = { uri = vim.uri_from_fname(name) },
    position = { line = row - 1, character = col },
  }
end

M._origin_params = origin_params

--- The keys for those two, from the options.
---@return { copy: hol4.Keys, insert: hol4.Keys }
local function action_keys()
  local keys = require('hol4').opts.search.keys or {}
  return { copy = keys.copy, insert = keys.insert }
end

--- Iterate a `hol4.Keys`: a string is one key, a list is several, and
--- `false` or nil is none at all, which is how a user turns a binding
--- off.
---@param keys? hol4.Keys
---@return fun(): string?
local function each_key(keys)
  local list = (type(keys) == 'table' and keys)
    or (type(keys) == 'string' and { keys })
    or {}
  local i = 0
  return function()
    i = i + 1
    return list[i]
  end
end

M._each_key = each_key

--- The same two keys in the shape `Snacks.picker` wants: a map from
--- the key to the name of an action, bound in both modes because the
--- picker's input starts in insert and `<Esc>` leaves it in normal.
---@return table<string, table>
local function snacks_keys()
  local keys, out = action_keys(), {}
  for lhs in each_key(keys.copy) do
    out[lhs] = { 'hol_copy_name', mode = { 'n', 'i' } }
  end
  for lhs in each_key(keys.insert) do
    out[lhs] = { 'hol_insert_name', mode = { 'n', 'i' } }
  end
  return out
end

---@param client vim.lsp.Client
---@param buf integer
---@param prompt string
---@param q hol4.Query
---@param cb fun(hits: hol4.SearchHit[])
---@return fun()? cancel
local function search(client, buf, prompt, q, cb)
  local sels = selectors(prompt, q.mode)
  if #sels == 0 or client:is_stopped() then return cb {} end
  local params = { selectors = sels, limit = q.limit, width = width() }
  for k, v in pairs(origin_params(q.origin)) do
    params[k] = v
  end
  local ok, id = client:request(
    '$/hol/search',
    params,
    function(err, result) cb(vim.tbl_map(hit, (not err and result) or {})) end,
    buf
  )
  return ok and function() client:cancel_request(id) end or nil
end

---@param client vim.lsp.Client
---@param buf integer
---@param q hol4.Query
local function snacks(client, buf, q)
  Snacks.picker.pick {
    title = q.title,
    live = true,
    supports_live = true,
    finder = function(_, ctx)
      ---@async
      return function(cb)
        local async = require('snacks.picker.util.async').running()
        local hits
        -- The finder runs in a fast event, where client:request isn't allowed
        vim.schedule(function()
          search(client, buf, ctx.filter.search, q, function(h)
            hits = h
            async:resume()
          end)
        end)
        while hits == nil do
          async:suspend()
        end
        for _, h in ipairs(hits) do
          cb {
            text = h.theory .. '$' .. h.name .. ' ' .. h.statement,
            hit = h,
            file = h.file,
            pos = h.line and { h.line, 0 } or nil,
            -- No source recorded (e.g. a theory from sigobj): show the
            -- statement instead, laid out as the server printed it
            preview = not h.file and { text = h.pretty } or nil,
          }
        end
      end
    end,
    format = function(item)
      local row = {
        { item.hit.theory .. '$', 'Comment' },
        { item.hit.name, 'Function' },
        { ' ' },
      }
      -- A row has no room to say what is wrong with a name, only that
      -- something is; the key that takes it says the rest.
      if #flags(item.hit) > 0 then row[#row + 1] = { '! ', 'WarningMsg' } end
      row[#row + 1] = { item.hit.statement, 'Normal' }
      return row
    end,
    preview = function(ctx)
      if ctx.item.file then return Snacks.picker.preview.file(ctx) end
      return Snacks.picker.preview.preview(ctx)
    end,
    actions = {
      hol_copy_name = function(picker, item)
        picker:close()
        if item then copy_name(item.hit, q.origin) end
      end,
      hol_insert_name = function(picker, item)
        -- Closed first: the picker owns the current window while it is
        -- up, and `insert_name' ends by selecting the one it wrote to.
        picker:close()
        if item then insert_name(item.hit, q.origin) end
      end,
    },
    win = { input = { keys = snacks_keys() } },
  }
end

---@param client vim.lsp.Client
---@param buf integer
---@param q hol4.Query
local function telescope(client, buf, q)
  local actions = require('telescope.actions')
  local action_state = require('telescope.actions.state')
  local conf = require('telescope.config').values
  local finders = require('telescope.finders')
  local pickers = require('telescope.pickers')
  local previewers = require('telescope.previewers')
  local sorters = require('telescope.sorters')
  local channel = require('plenary.async.control').channel

  local cancel = function() end
  pickers
    .new({}, {
      prompt_title = q.title,
      -- Called inside a plenary coroutine, as for Telescope's own dynamic
      -- workspace symbols
      finder = finders.new_dynamic {
        fn = function(prompt)
          local tx, rx = channel.oneshot()
          cancel()
          cancel = search(client, buf, prompt or '', q, tx) or function() end
          return rx()
        end,
        entry_maker = function(h)
          -- A row has no room to say what is wrong with a name, only
          -- that something is; the key that takes it says the rest.
          local mark = #flags(h) > 0 and '! ' or ''
          local prefix = mark .. h.theory .. '$'
          return {
            value = h,
            ordinal = prefix .. h.name .. ' ' .. h.statement,
            display = function()
              return prefix .. h.name .. ' ' .. h.statement,
                {
                  { { 0, #mark }, 'WarningMsg' },
                  { { #mark, #prefix }, 'Comment' },
                  { { #prefix, #prefix + #h.name }, 'Function' },
                }
            end,
            filename = h.file,
            lnum = h.line,
          }
        end,
      },
      -- The server has already matched; fuzzy re-filtering would drop
      -- term-pattern hits
      sorter = sorters.highlighter_only {},
      previewer = previewers.new_buffer_previewer {
        title = 'HOL theorem',
        get_buffer_by_name = function(_, entry) return entry.filename end,
        define_preview = function(self, entry)
          if not entry.filename then
            -- Split: `nvim_buf_set_lines' rejects a string with a
            -- newline in it, and this one has the printer's.
            vim.api.nvim_buf_set_lines(
              self.state.bufnr,
              0,
              -1,
              false,
              vim.split(entry.value.pretty, '\n')
            )
            return
          end
          conf.buffer_previewer_maker(entry.filename, self.state.bufnr, {
            bufname = self.state.bufname,
            winid = self.state.winid,
            callback = function()
              if
                not (entry.lnum and vim.api.nvim_win_is_valid(self.state.winid))
              then
                return
              end
              pcall(
                vim.api.nvim_win_set_cursor,
                self.state.winid,
                { entry.lnum, 0 }
              )
              vim.api.nvim_win_call(
                self.state.winid,
                function() vim.cmd('normal! zt') end
              )
            end,
          })
        end,
      },
      attach_mappings = function(prompt_bufnr, map)
        -- Nowhere to jump for a theorem without a recorded source
        actions.select_default:replace_if(function()
          local entry = action_state.get_selected_entry()
          return entry ~= nil and entry.filename == nil
        end, function() actions.close(prompt_bufnr) end)
        -- The name is what a search is usually asked for: to write
        -- into the proof underway.
        local function act(fn)
          return function()
            local entry = action_state.get_selected_entry()
            actions.close(prompt_bufnr)
            if entry then fn(entry.value, q.origin) end
          end
        end
        local keys = action_keys()
        for lhs in each_key(keys.copy) do
          map({ 'i', 'n' }, lhs, act(copy_name))
        end
        for lhs in each_key(keys.insert) do
          map({ 'i', 'n' }, lhs, act(insert_name))
        end
        return true
      end,
    })
    :find()
end

---@param client vim.lsp.Client
---@param buf integer
---@param q hol4.Query
local function select(client, buf, q)
  vim.ui.input({ prompt = q.title .. ': ' }, function(prompt)
    if not prompt or vim.trim(prompt) == '' then return end
    search(client, buf, prompt, q, function(hits)
      if #hits == 0 then
        vim.notify('hol4: no theorems found for ' .. prompt)
        return
      end
      vim.ui.select(hits, {
        prompt = q.title,
        format_item = function(h)
          return h.theory .. '$' .. h.name .. ' ' .. h.statement
        end,
      }, function(h)
        if not h then return end
        if not h.file then
          -- No source recorded (e.g. a theory from sigobj).  The
          -- printer's layout, which `vim.notify' can show over several
          -- lines where a picker row could not.
          vim.notify(h.theory .. '$' .. h.name .. ':\n' .. h.pretty)
          return
        end
        vim.cmd.edit(vim.fn.fnameescape(h.file))
        if h.line then pcall(vim.api.nvim_win_set_cursor, 0, { h.line, 0 }) end
      end)
    end)
  end)
end

---@class hol4.SearchOpts
--- `'name'`: words are fragments of the theorem's name. `'term'`: the text is
--- a term pattern. (default: `'name'`)
---@field mode? hol4.SearchMode
--- Most results to ask for (default: the `search.limit` option)
---@field limit? integer
---@field picker? 'snacks'|'telescope'|'select'

---@param opts? hol4.SearchOpts
function M.open(opts)
  opts = opts or {}
  local mode = opts.mode or 'name'
  local client = vim.lsp.get_clients({ bufnr = 0, name = 'hol' })[1]
    or vim.lsp.get_clients({ name = 'hol' })[1]
  if not client then
    vim.notify('hol4: no server running', vim.log.levels.WARN)
    return
  end
  local buf = assert(next(client.attached_buffers))
  local q = {
    mode = mode,
    limit = opts.limit or require('hol4').opts.search.limit or 200,
    title = mode == 'term' and 'HOL theorems by term' or 'HOL theorems by name',
    -- The window the search was asked from, for the key that writes a
    -- name back into it.  Taken now: a picker takes the cursor with
    -- it, so by the time the key is pressed this is no longer the
    -- current window.
    origin = vim.api.nvim_get_current_win(),
  }

  local picker = opts.picker or require('hol4').opts.picker
  if not picker then
    picker = (rawget(_G, 'Snacks') and Snacks.picker) and 'snacks'
      or pcall(require, 'telescope') and 'telescope'
      or 'select'
  end
  if picker == 'snacks' then
    -- Asked for by name, snacks may not have been loaded yet: the
    -- auto-detection above reads the global, and `snacks()' indexes
    -- it, so without this an explicit `picker = "snacks"' under lazy
    -- loading is an "attempt to index global 'Snacks'".
    pcall(require, 'snacks')
    if not rawget(_G, 'Snacks') then
      vim.notify('hol4: snacks.nvim is not available', vim.log.levels.WARN)
      return select(client, buf, q)
    end
    snacks(client, buf, q)
  elseif picker == 'telescope' then
    telescope(client, buf, q)
  else
    select(client, buf, q)
  end
end

-- Search by name: ``` ``term`` ``` for a term pattern
function M.by_name() M.open { mode = 'name' } end

-- Search by term pattern: `"name"` for a fragment of the name
function M.by_term() M.open { mode = 'term' } end

return M
