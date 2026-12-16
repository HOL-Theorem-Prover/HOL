-- Offline checks for the plugin: every Lua file named on the command
-- line is parsed, and the pure parts of search.lua are run.
--
--   texlua test/offline.lua lua/hol4/*.lua
--
-- Any Lua 5.3 will do; `texlua' is named because a machine with a
-- TeX installation has one without having nvim.  This is not a
-- substitute for driving the plugin -- nothing here reaches a server
-- or a picker -- but it catches a syntax error and the layout rules
-- that search results depend on, which is what can be checked where
-- nvim is not installed.
-- `arg', not `...': at texlua's top level `...' is empty, so a loop
-- over it checks nothing and prints nothing, which reads exactly like
-- a clean run.
local files = {}
for i = 1, #arg do
  files[i] = arg[i]
end
local failed = 0

local function check(what, ok, got)
  if ok then
    print('  ok   ' .. what)
  else
    failed = failed + 1
    print('  FAIL ' .. what .. '  got: ' .. tostring(got))
  end
end

for _, f in ipairs(files) do
  local chunk, err = loadfile(f)
  check('parses: ' .. f, chunk ~= nil, err)
end

-- `hit' and `width' only touch vim.trim, vim.uri_to_fname, vim.o and
-- the plugin's own opts, so a small stub is enough to run them for
-- real rather than reading them.
vim = {
  trim = function(s) return (s:gsub('^%s+', ''):gsub('%s+$', '')) end,
  uri_to_fname = function(u) return (u:gsub('^file://', '')) end,
  o = { columns = 120 },
  split = function(s, sep)
    local out = {}
    for piece in (s .. sep):gmatch('(.-)' .. sep) do
      out[#out + 1] = piece
    end
    return out
  end,
  tbl_map = function(fn, t)
    local out = {}
    for i, v in ipairs(t) do
      out[i] = fn(v)
    end
    return out
  end,
  lsp = { get_clients = function() return {} end },
  notify = function() end,
  ui = {},
  -- One window, number 7, showing `/h/fooScript.sml` with the cursor
  -- on line 12 (1-based, as nvim counts) at byte 3.  Enough to run
  -- `_origin_params' and `_reference''s fallback for real.
  api = {
    nvim_win_is_valid = function(w) return w == 7 end,
    nvim_win_get_buf = function() return 1 end,
    nvim_buf_get_name = function() return '/h/fooScript.sml' end,
    nvim_win_get_cursor = function() return { 12, 3 } end,
  },
  uri_from_fname = function(p) return 'file://' .. p end,
  -- `:t' is the only modifier the plugin's pure parts ask for.
  fn = {
    fnamemodify = function(p, m)
      assert(m == ':t', m)
      return p:match('[^/]*$')
    end,
  },
  log = { levels = { WARN = 3 } },
}
local opts = { search = { limit = 200 } }
package.preload['hol4'] = function() return { opts = opts } end

-- `search.lua' is the one whose pure functions are exercised below;
-- the rest are parsed only.  Picked out by name rather than taken as
-- the first argument: the documented invocation names the files with a
-- shell glob, which sorts them, so the first is `goals.lua' -- and
-- `dofile'ing that runs at once into an `nvim_create_namespace' no
-- stub here answers.
local target = arg[1]
for _, f in ipairs(files) do
  if f:find('search%.lua$') then target = f end
end
local search = dofile(target)

-- The statement arrives from the server already broken into lines.  A
-- picker row is one line, so the row's copy is flattened -- but the
-- preview's must not be, which is what was wrong: there was only one
-- copy and it was the flattened one.
local h = search._hit {
  name = 'ADD_ASSOC',
  theory = 'arithmetic',
  class = 'Thm',
  statement = '\226\138\162 !m n p.\n  m + (n + p) = m + n + p',
  uri = 'file:///h/arithmeticScript.sml',
  line = 312,
}
check(
  "the row's statement is one line",
  not h.statement:find('\n') and h.statement:find('p%. +m %+'),
  h.statement
)
check(
  "the preview keeps the printer's break",
  h.pretty:find('p%.\n  m %+') ~= nil,
  h.pretty
)
check('and the two are not the same string', h.pretty ~= h.statement, h.pretty)
check(
  'the location comes through',
  h.file == '/h/arithmeticScript.sml' and h.line == 312,
  h.file
)

local none = search._hit {
  name = 'T_DEF',
  theory = 'bool',
  class = 'Def',
  statement = '\226\138\162 T',
  line = 0,
}
check('a hit with no source has no file', none.file == nil, none.file)

-- Width: about half the editor by default, the option when set, and
-- never below the 20 the server would refuse.
check(
  'the default width is about half the columns',
  search._width() == 54,
  search._width()
)
opts.search.width = 72
check('an explicit width wins', search._width() == 72, search._width())
opts.search.width = 3
check(
  'a width the server would refuse is lifted to 20',
  search._width() == 20,
  search._width()
)
opts.search.width = nil
vim.o.columns = 20
check(
  'and a narrow editor does not ask for a negative width',
  search._width() == 20,
  search._width()
)

-- How a hit has to be written in the script searched from, and what
-- is wrong with writing it there.  The server decides both: it is the
-- one that has read the script's `Ancestors' line.
local served = search._hit {
  name = 'ADD_COMM',
  theory = 'arithmetic',
  class = 'Thm',
  statement = '\226\138\162 T',
  reference = 'ADD_COMM',
  alsoIn = { 'numeral' },
}
check(
  "the server's reference wins",
  search._reference(served, 7) == 'ADD_COMM',
  search._reference(served, 7)
)
check(
  'a name in scope elsewhere too is called out',
  search._flags(served)[1] == 'ADD_COMM is also in numeralTheory',
  search._flags(served)[1]
)

local masked = search._hit {
  name = 'ADD_COMM',
  theory = 'arithmetic',
  class = 'Thm',
  statement = '\226\138\162 T',
  reference = 'arithmeticTheory.ADD_COMM',
  maskedBy = 'numeral',
  alsoIn = { 'numeral' },
}
-- Without a `Theory' suffix: the masker is often the script itself,
-- where there is no such structure to name.
check(
  'a masked name says whose it is here',
  search._flags(masked)[1] == "bare ADD_COMM here is numeral's, not this one",
  search._flags(masked)[1]
)

local later = search._hit {
  name = 'lemma',
  theory = 'foo',
  class = 'Thm',
  statement = '\226\138\162 T',
  reference = 'lemma',
  later = true,
}
check(
  'a theorem from further down the file is flagged',
  #search._flags(later) == 1
    and search._flags(later)[1]:find('further down', 1, true) ~= nil,
  search._flags(later)[1]
)

-- The fallback, for a server that sent no `reference': the file name,
-- which is all a client can read for itself.
local bare = search._hit {
  name = 'lemma',
  theory = 'foo',
  class = 'Thm',
  statement = '\226\138\162 T',
}
check(
  'with no reference, the script\'s own theorem is bare',
  search._reference(bare, 7) == 'lemma',
  search._reference(bare, 7)
)
check(
  'and anything else is qualified',
  search._reference(served, 7) ~= nil
    and search._reference(
        search._hit { name = 'X', theory = 'bar', statement = '' },
        7
      )
      == 'barTheory.X',
  search._reference(
    search._hit { name = 'X', theory = 'bar', statement = '' },
    7
  )
)
check('and a hit with nothing wrong has no flags', #search._flags(bare) == 0)

-- Where the answers are going, which is what lets the server say any
-- of the above.
local origin = search._origin_params(7)
check(
  'the origin names the script',
  origin.textDocument.uri == 'file:///h/fooScript.sml',
  origin.textDocument and origin.textDocument.uri
)
check(
  'and the cursor, 0-based by line as LSP counts',
  origin.position.line == 11 and origin.position.character == 3,
  origin.position and origin.position.line
)
check(
  'a window that is gone sends no origin at all',
  next(search._origin_params(99)) == nil
)
check('and so does no window', next(search._origin_params(nil)) == nil)

print(
  failed == 0 and '\nall checks passed'
    or ('\n' .. failed .. ' check(s) failed')
)
os.exit(failed == 0 and 0 or 1)
