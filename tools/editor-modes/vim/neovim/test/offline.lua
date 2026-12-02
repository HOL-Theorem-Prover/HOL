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
  api = {},
  fn = {},
  log = { levels = {} },
}
local opts = { search = { limit = 200 } }
package.preload['hol4'] = function() return { opts = opts } end

-- The first file named is the one whose pure functions are exercised
-- below; the rest are parsed only.
local search = dofile(arg[1])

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

print(
  failed == 0 and '\nall checks passed'
    or ('\n' .. failed .. ' check(s) failed')
)
os.exit(failed == 0 and 0 or 1)
