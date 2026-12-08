# Moving the text of a new planet into the i18n files

Workflow for a planet whose `Introduction`/`Conclusion`/`Hint` texts were first drafted in German
(or any other language) directly in the `.lean` files.
First used for the planet `Flux`.

**Always run `lake` from the project root `robo2`** (for example `env -C <path>/robo2 lake build`).
Some checks (for example the `Image` command and the i18n step of `Game.lean`) use paths relative
to the working directory, and `lake` caches their warnings and replays them on later builds.

## Background: how the placeholders work

* In the `.lean` files, every `Introduction`, `Conclusion` and `Hint` string is a *msgid*.
  `lake build` collects these into `.i18n/template/Game.pot`.
* While collecting, every *snippet* is replaced by a placeholder `§0`, `§1`, … (numbered in order
  of appearance **in the msgid**), and the values are recorded as comments `#. §n: …`.
  A snippet is anything between backticks (inline code, also fenced code blocks with ```)
  or between `$ … $` / `$$ … $$` (LaTeX). The value includes the delimiters.
* A translation (`msgstr`) must use the same placeholders; the game puts the snippet values of
  the msgid back in. So the snippets in a translation are never translated.
* The Lean string escapes apply to the snippet values: in `Hint` strings (interpolated strings) a
  literal `{` is written `\{`, and `\` is written `\\`; in `Introduction`/`Conclusion`
  strings only `\\` is needed. The snippet values in the `.pot` are the *unescaped* strings.
* Interpolations like `{h}` in hints are not snippets.
* The game trims leading and trailing whitespace of each string.
* `Hint` removes all spaces at the beginning of each line of the string (so indentation in
  the source is free, we indent continuation lines by two more spaces than the `Hint`).
  `Introduction` and `Conclusion` keep them, so start those lines in column 0.

## The workflow

### 1. Replace the drafted strings by msgids (in the `.lean` files)

* **Save the original texts first**, together with the msgid each belongs to, in
  `docs/i18n-drafts/<Planet>.de.json` (entries `{"msgid": …, "de": …, "where": file:line}`).
  The file can be deleted once the texts are in the `.po` files.
* **Hints:** `[Hint abcde] short English text`. `abcde` is a unique identifier (we use
  `<planet><level><letter>`, for example `flux06a`). Hints with exactly the same text
  (for example in different `Branch`es) share one msgid.
* **Introductions/Conclusions:** `Intro <Planet> L<nn>`, `Conclusion <Planet> L<nn>` and
  `Intro <Planet>` for the planet. If the German text contains snippets, the msgid has to
  contain them too (see below), e.g. `Conclusion Flux L06: `nhdsWithin_le_nhds``.
* The msgid contains **only the mathematics, no story**, in simple English.
* **Every snippet of the drafted text must occur in the msgid, exactly once as a snippet.**
  If a quantity occurs several times in the msgid, only the first occurrence gets backticks
  or dollars. Example: German "Sind `a` und `b` natürliche Zahlen, und ist `a` kleiner als `c`"
  becomes "For natural numbers `a` and `c` with a smaller than c" (the second `a` and
  the second `c` are plain text).
  A snippet may occur several times in the German text; it then uses the same placeholder
  several times.
* Do not use `[Hint …]`, `Intro` or similar tags for anything else.

### 2. Regenerate the template

`lake build` (from `robo2`) regenerates `.i18n/template/Game.pot`. Check that the new entries
appear, that the snippets are replaced by `§n` and that the `#. §n:` comments have the right
values (the old entries of the planet should disappear from the template).

### 3. Update all `.po` files

`.i18n/normalize-po.sh` brings every `.i18n/xx/Game.po` in line with the template (same entries in
the same order, new entries untranslated, removed entries kept as obsolete `#~` entries,
no fuzzy matching, translations are never changed).

### 4. Write the saved texts into the `.po` file

For each msgid, put the saved German text into `msgstr` of `.i18n/de/Game.po`, replacing every
snippet by the placeholder it has in the `.pot` entry: match by *value* (the number of a
placeholder follows the msgid, not the German text). Then check:
* every `§n` of the msgid occurs in the msgstr,
* no snippet is left over in the msgstr,
* `lake build` and `.i18n/normalize-po.sh` leave the file unchanged.

Afterwards the `.po` file is the source of truth for the German text.

## Checklist for a new planet

1. Draft the story and hints in the `.lean` files (any language).
2. Review them (mathematics, didactics, style).
3. Steps 1 to 4 above.
4. Remove the draft file and old comments from the `.lean` files.

## Practical notes (learned with Flux)

* **Interpolations.** A hint such as `Hint "Try `apply foo {h}`"` reaches the i18n layer as
  `` `apply foo «{h}»` ``; the `«{h}»` stays inside the snippet value and in the German
  `msgstr`'s snippet. In the Lean source write `{h}` (not `«{h}»`). Other literal braces in a
  `Hint` must be written `\{` (e.g. `$\\mathbb\{R}$`), backslashes doubled.
* **Indentation.** `Hint` removes leading spaces of every line, so continuation lines may be
  indented (we use 4 spaces); fenced blocks in the msgid are then still unindented at runtime.
  `Introduction`/`Conclusion` do not strip, so keep their msgids on one line.
* **Snippet bookkeeping.** In the msgid every *distinct* German snippet value must occur exactly
  once as a snippet. Repeated mentions are written without backticks/dollars. `§n` follows the
  msgid's order, so map German snippets to placeholders by value.
* **Duplicates.** Identical hints in one level (e.g. a repeated "coffee bean" hint) share one msgid;
  `lake build` prints a harmless "duplicate msgid" warning for them (as for older planets).
* **po layout.** After `normalize-po.sh` a multi-line entry reads `msgid ""` followed by one
  quoted line per `\n`; `msgstr` is written the same way.
* **Checks used.** (a) Before editing: every German snippet value is in the msgid, once.
  (b) After filling `de/Game.po`: rebuild the German text from `msgstr` + the msgid's snippet values
  and compare it with the saved draft; `msgfmt --check` passes.
* Saved German originals: `docs/i18n-drafts/<Planet>.de.json` (`msgid`, `de`, `where`).
* Run `lake build` from `robo2` (`env -C`), never from elsewhere.
