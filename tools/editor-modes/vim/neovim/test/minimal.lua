-- Minimal init for the plugin's own tests.
--
-- The plugin directory is this file's grandparent; plenary (and, if
-- you want to drive a picker by hand, telescope and snacks) are
-- looked for in `$HOL4_NVIM_PLUGINS`, a directory holding checkouts
-- named as upstream names them.  Nothing is installed and nothing is
-- assumed about where: a machine without them runs `test/offline.lua`
-- instead, which needs no nvim at all.
local here = vim.fn.fnamemodify(debug.getinfo(1, 'S').source:sub(2), ':p:h')
vim.opt.runtimepath:append(vim.fn.fnamemodify(here, ':h'))

local plugins = os.getenv('HOL4_NVIM_PLUGINS')
if plugins then
  for _, p in ipairs { 'plenary.nvim', 'telescope.nvim', 'snacks.nvim' } do
    local dir = plugins .. '/' .. p
    if vim.fn.isdirectory(dir) == 1 then vim.opt.runtimepath:append(dir) end
  end
end

vim.opt.swapfile = false
