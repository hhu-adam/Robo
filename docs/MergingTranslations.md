# Merging branches (translation files)

*Temporary note for the time while `main` and `main-v2` exist side by side. Delete this file once `main-v2` has become the new `main`.*

The translation files `.i18n/*/Game.po` are merged by a custom git merge driver,
`.i18n/po-merge.py`, which merges them entry by entry (per `msgid`) instead of line by line.
Changes to different entries therefore never conflict, regardless of how the entries are ordered.
The generated files `.i18n/template/Game.pot` and `.i18n/*/Game.json` simply keep the version
of the current branch during a merge; they are regenerated afterwards.

## One-time setup (per clone)

The drivers are declared in `.gitattributes`, but git only uses them once they are configured.
Run this once inside your clone (worktrees of the same clone share the configuration):

```
git config merge.po.name "gettext po merge"
git config merge.po.driver "python3 .i18n/po-merge.py %O %A %B"
git config merge.generated.name "keep ours; regenerate after merging"
git config merge.generated.driver true
```

This requires `python3` and the gettext tools (`msgmerge`, `msgcat`).
Without this configuration, git falls back to its usual line-based merge, which tends to produce
many spurious conflicts in the `.po` files.

## Merging, e.g. `main` into `main-v2`

```
git switch main-v2
git merge main
lake build                       # regenerates .i18n/template/Game.pot
.i18n/normalize-po.sh            # syncs all .po files with Game.pot, removes line wrapping
lake exe i18n --export-json      # regenerates .i18n/*/Game.json
git add .i18n
git commit                       # or `git merge --continue` if the merge stopped
```

If both branches changed the *same* translation in different ways, git still reports a conflict.
The driver then keeps the current branch's translation, marks the entry as fuzzy, and adds a comment
`# MERGE CONFLICT: the other branch has this translation:` followed by the other version.
Choose the right translation (e.g. in Poedit), delete the comment, remove the fuzzy flag if appropriate,
and `git add` the file.

Note: GitHub does not use custom merge drivers. If a pull request shows conflicts in `.po` files,
merge it locally as above and push the result.
