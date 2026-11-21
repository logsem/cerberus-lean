# Consumer note for Cirilline: Core fragments with holes in `CoreParser` (2026-11-21)

From: the `feature/core-parser-holes` worker [AGENT]. Record `docs/2026-11-21_core-parser-holes-record.md`.
Cirilline requires this package by path (`../cerberus-lean/lean_frontend`), so the note applies to the checkout
it builds against, from the landing of `feature/core-parser-holes`.

What is new, in one paragraph: two entry points, `CoreParser.parseExprFragment` and
`CoreParser.parsePexprFragment`, parse ONE effectful or pure Core expression (whitespace and comments around it
allowed, nothing else) in which `@[text]` is a hole. The parser does not read `text` (brackets nest; it is
trimmed); it returns a symbol recording the hole, which you replace. Nothing else in the parser changed for Core
text: `parseFile` and `parseLibraryFile` parse every Core text as before and now refuse a text with a hole, so
`core_main` sees the same terms (`a12File_eq` and `a13File_eq` still hold by `rfl` against this branch, record
§2.4).

What you get and must do:

- **Where a hole may go, and what it becomes.** `Hole.toSym h = Symbol h.kind.digest h.offset (SD_Id h.text)`,
  with digest `@hole:sym`, `@hole:pexpr` or `@hole:expr`, and `offset` the byte offset of the `@` in the input
  string. `Hole.ofSym?` decodes one (`Hole.ofSym?_toSym`, by `rfl`).
  - Kind `sym`: every place the parser reads a symbol. That covers `let`/`let weak`/`let strong`/`case` binders
    and the binders of tuple patterns, `save` labels and parameters, `run` labels, and `struct`/`union` tags.
  - Kind `pexpr`: a pure-expression atom, as `PEsym <hole>`. A hole followed by `(` is a callee instead,
    `PEcall (Sym <hole of kind sym>) args`.
  - Kind `expr`: an effectful-expression atom, as `Expr _ (Epure (Pexpr _ () (PEsym <hole>)))`. Replace the WHOLE
    node, not just the symbol: Core has no bare symbol in that position.
  - Nowhere else: types, ctypes, values, memory orders and impl constants have no holes. A text containing an
    unbalanced `]` cannot be a hole's text.
- **Replace every hole before using the term.** A hole symbol is an ordinary `sym` to the semantics: it never equals
  a parsed name (its digest is not `""`), but an unreplaced one would run as an unbound symbol. Replace outermost
  first (an `expr` node contains a `pexpr`-shaped `PEsym`).
- **Names outside holes are interned as in a file**: `Symbol "" (String.hash name) (SD_Id name)`. To require that
  every symbol come from a hole, refuse the symbols with digest `""` after parsing.
- **The term is the parser's term, before `convert_expr`.** `convert_expr` maps annotations only and never
  inspects a symbol, so you may convert first and splice after, as `core_main` does. A term you splice into an
  `expr` hole must then already be in converted form.
- **Positions.** Parse-time location markers are erased to `Loc.unknown` as `parseFile` erases them; a fragment
  without holes is exactly the body a file with the same procedure yields (`testHoles`, "fragment = file body").
  A parse error message carries the byte offset into the input.
- **Renaming.** `CoreParser.renameExpr`/`renamePexpr` (the libc stitch's traversal, now public) rename every symbol
  through a `RenameCtx`; the tests use them to check a fragment with holes against the same fragment with names.

New public names in namespace `CoreParser`: `HoleKind` (`sym`, `pexpr`, `expr`), `HoleKind.digest`, `Hole`,
`Hole.toSym`, `Hole.ofSym?`, `Hole.ofSym?_toSym`, `parseExprFragment`, `parsePexprFragment`, `renameExpr`,
`renamePexpr`. A consumer that opens `CoreParser` and defines one of these names unqualified would now see an
ambiguity. That is the only effect on a consumer that does not call the new entry points; cerberus-sl and
cerberus-caesium get no note for this reason (record §0).
