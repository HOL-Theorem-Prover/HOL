-- The pickers themselves: that they open, that the copy/insert keys
-- reach them, and that a request carries the width.
--
-- Needs telescope and snacks on the runtimepath (see test/minimal.lua
-- and $HOL4_NVIM_PLUGINS); each picker's block is skipped where its
-- plugin is not installed, so this file is runnable with neither.
--
-- A stub LSP client stands in for the server: these tests are about
-- what the plugin asks and what it binds, not about what HOL answers.
local search = require('hol4.search')

local hits = {
  {
    name = 'ADD_COMM',
    theory = 'arithmetic',
    class = 'Thm',
    statement = '⊢ !m n.\n  m + n = n + m',
    uri = 'file:///h/arithmeticScript.sml',
    line = 310,
  },
}

local nth = 0
local last_params

--- Put a stub client in front of `search`, and a script buffer under
--- the cursor for it to be attached to.
local function stub_client()
  vim.cmd('new')
  nth = nth + 1
  local buf = vim.api.nvim_get_current_buf()
  vim.api.nvim_buf_set_name(buf, '/h/' .. nth .. '/fooScript.sml')
  last_params = nil
  vim.lsp.get_clients = function()
    return {
      {
        attached_buffers = { [buf] = true },
        is_stopped = function() return false end,
        request = function(_, _, params, cb)
          last_params = params
          cb(nil, hits)
          return true, 1
        end,
        cancel_request = function() end,
      },
    }
  end
  return buf
end

--- Every picker input buffer that exists now.
---
--- A set, and gathered before opening, because closing a snacks
--- picker leaves its input buffer behind: scanning for "an input
--- buffer" after the fact finds the *previous* test's, which still
--- carries that test's keys.  A control that reads a stale buffer
--- proves nothing, and reads exactly like a passing one.
local function input_buffers()
  local out = {}
  for _, b in ipairs(vim.api.nvim_list_bufs()) do
    local ok, ft = pcall(vim.api.nvim_get_option_value, 'filetype', { buf = b })
    if ok and (ft == 'TelescopePrompt' or ft == 'snacks_picker_input') then
      out[b] = true
    end
  end
  return out
end

--- The input buffer a picker has just opened: one that was not there
--- before.
---@param before table<integer, boolean>
local function prompt_buf(before)
  local found
  vim.wait(3000, function()
    for b in pairs(input_buffers()) do
      if not before[b] then
        found = b
        return true
      end
    end
    return false
  end, 50)
  return found
end

--- Every key mapped in BUF, in insert or normal mode, upper-cased as
--- nvim reports `<C-y>` either way round.
local function mapped(buf)
  local out = {}
  for _, mode in ipairs { 'i', 'n' } do
    for _, m in ipairs(vim.api.nvim_buf_get_keymap(buf, mode)) do
      out[m.lhs:upper()] = true
    end
  end
  return out
end

local function has_plugin(name) return pcall(require, name) end

describe('a request', function()
  it('carries the width the statements are to be laid out at', function()
    -- Through `select', which prompts rather than searching as you
    -- type, so exactly one request is made and it is this one.
    stub_client()
    local input, select = vim.ui.input, vim.ui.select
    vim.ui.input = function(_, cb) cb('"ASSOC"') end
    vim.ui.select = function() end
    search.open { picker = 'select', mode = 'name' }
    vim.ui.input, vim.ui.select = input, select

    assert.is_truthy(last_params)
    assert.is_number(last_params.width)
    -- The bound the server would otherwise refuse, answering at its
    -- own width instead.
    assert.is_true(last_params.width >= 20)
    assert.same({ '"ASSOC"' }, last_params.selectors)
  end)
end)

for _, picker in ipairs { 'telescope', 'snacks' } do
  describe(picker .. ' picker', function()
    local plugin = picker == 'telescope' and 'telescope' or 'snacks'
    it('opens, and binds the keys that take a name away', function()
      if not has_plugin(plugin) then
        pending(plugin .. ' is not installed')
        return
      end
      stub_client()
      local before = input_buffers()
      assert.is_true(pcall(search.open, { picker = picker, mode = 'name' }))
      local buf = prompt_buf(before)
      assert.is_truthy(buf)
      local keys = mapped(buf)
      -- The defaults; a user who rebinds them gets whatever they say,
      -- which `each_key' covers.
      assert.is_true(keys['<C-Y>'] == true)
      assert.is_true(keys['<C-O>'] == true)
      vim.cmd('silent! close')
    end)

    it('and binds neither when both are turned off', function()
      if not has_plugin(plugin) then
        pending(plugin .. ' is not installed')
        return
      end
      -- The control for the test above: with the options off, a key
      -- that is still bound was never ours, and the assertion above
      -- was proving nothing.
      local hol4 = require('hol4')
      local was = hol4.opts.search.keys
      hol4.opts.search.keys = { copy = false, insert = false }
      stub_client()
      local before = input_buffers()
      assert.is_true(pcall(search.open, { picker = picker, mode = 'name' }))
      local buf = prompt_buf(before)
      hol4.opts.search.keys = was
      assert.is_truthy(buf)
      local keys = mapped(buf)
      assert.is_nil(keys['<C-Y>'], vim.inspect(vim.tbl_keys(keys)))
      assert.is_nil(keys['<C-O>'], vim.inspect(vim.tbl_keys(keys)))
      vim.cmd('silent! close')
    end)
  end)
end
