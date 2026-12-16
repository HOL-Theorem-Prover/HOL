-- What a search result is usually wanted for: its name, written into
-- the proof underway.  Driven under a real nvim with plenary.busted:
--
--   nvim --headless -u test/minimal.lua \
--        -c "PlenaryBustedDirectory test/ { minimal_init = 'test/minimal.lua' }"
--
-- No server and no picker here -- the action functions are called
-- directly, which is where the behaviour lives.  `test/offline.lua`
-- covers the parts that need no nvim at all.
local search = require('hol4.search')

-- Each fixture gets its own directory: the basename is what decides
-- the theory, and two buffers may not share a full path.
local nth = 0

---@return integer win, integer buf
local function script_window(name, lines)
  vim.cmd('new')
  nth = nth + 1
  local win = vim.api.nvim_get_current_win()
  local buf = vim.api.nvim_get_current_buf()
  vim.api.nvim_buf_set_name(buf, '/h/' .. nth .. name)
  vim.api.nvim_buf_set_lines(buf, 0, -1, false, lines)
  return win, buf
end

local function hit(name, theory)
  return {
    name = name,
    theory = theory,
    class = 'Thm',
    statement = '⊢ T',
    pretty = '⊢ T',
  }
end

describe('the name a script needs', function()
  it('qualifies a theorem from another theory', function()
    local win = script_window('/fooScript.sml', { '' })
    assert.equals(
      'arithmeticTheory.ADD_COMM',
      search._reference(hit('ADD_COMM', 'arithmetic'), win)
    )
  end)

  it('leaves bare one the script is itself proving', function()
    -- Inside fooScript.sml there is no `fooTheory' structure yet, so
    -- the qualified form is the one that will not compile.
    local win = script_window('/fooScript.sml', { '' })
    assert.equals('lemma', search._reference(hit('lemma', 'foo'), win))
  end)

  it('does not take a prefix for a match', function()
    local win = script_window('/foobarScript.sml', { '' })
    assert.equals('fooTheory.X', search._reference(hit('X', 'foo'), win))
  end)

  it(
    'qualifies rather than guessing with no window',
    function()
      assert.equals('fooTheory.X', search._reference(hit('X', 'foo'), nil))
    end
  )

  it('and with a window that has since been closed', function()
    local win = script_window('/fooScript.sml', { '' })
    vim.api.nvim_win_close(win, true)
    assert.equals('fooTheory.X', search._reference(hit('X', 'foo'), win))
  end)

  it('treats a buffer that is not a script as another theory', function()
    local win = script_window('/selftest.sml', { '' })
    assert.equals('fooTheory.X', search._reference(hit('X', 'foo'), win))
  end)
end)

describe('copying a name', function()
  it('puts it in the unnamed register', function()
    local win = script_window('/fooScript.sml', { '' })
    vim.fn.setreg('"', 'something else')
    search._copy_name(hit('ADD_COMM', 'arithmetic'), win)
    assert.equals('arithmeticTheory.ADD_COMM', vim.fn.getreg('"'))
  end)
end)

describe('inserting a name', function()
  it('writes at the cursor of the window searched from', function()
    -- The regression the VS Code pane had and the emacs buffer had to
    -- avoid: the name must land where the user left the cursor, not
    -- at the top of the file.
    local win = script_window('/fooScript.sml', {
      'Proof',
      '  simp[] >>',
      'QED',
    })
    vim.api.nvim_win_set_cursor(win, { 2, 11 })
    -- Stand somewhere else entirely, as a picker would have.
    vim.cmd('new')
    assert.are_not.equals(win, vim.api.nvim_get_current_win())

    search._insert_name(hit('ADD_COMM', 'arithmetic'), win)

    assert.same({
      'Proof',
      '  simp[] >>arithmeticTheory.ADD_COMM',
      'QED',
    }, vim.api.nvim_buf_get_lines(
      vim.api.nvim_win_get_buf(win),
      0,
      -1,
      false
    ))
  end)

  it('leaves the cursor after the text, and there', function()
    local win = script_window('/fooScript.sml', { 'ASSUME ' })
    vim.api.nvim_win_set_cursor(win, { 1, 6 })
    vim.cmd('new')

    search._insert_name(hit('ADD_COMM', 'arithmetic'), win)

    -- Selected, so the proof can be carried on with.
    assert.equals(win, vim.api.nvim_get_current_win())
    local row, col = unpack(vim.api.nvim_win_get_cursor(win))
    assert.equals(1, row)
    -- On the last character of what was written: one more keystroke
    -- continues the name rather than landing inside it.
    assert.equals(#'ASSUME arithmeticTheory.ADD_COMM' - 1, col)
  end)

  it('says so rather than throwing when the window is gone', function()
    local win = script_window('/fooScript.sml', { '' })
    vim.api.nvim_win_close(win, true)
    local said
    local notify = vim.notify
    vim.notify = function(msg) said = msg end
    local ok = pcall(search._insert_name, hit('X', 'foo'), win)
    vim.notify = notify
    assert.is_true(ok)
    assert.is_truthy(said and said:match('no window'))
  end)
end)

describe('the picker keys', function()
  it('read a single key, a list, and off', function()
    local function collect(keys)
      local out = {}
      for k in search._each_key(keys) do
        out[#out + 1] = k
      end
      return out
    end
    assert.same({ '<C-y>' }, collect('<C-y>'))
    assert.same({ '<C-y>', '<leader>y' }, collect { '<C-y>', '<leader>y' })
    -- `false' is how a user turns a binding off; it must not become a
    -- key named "false".
    assert.same({}, collect(false))
    assert.same({}, collect(nil))
  end)
end)
