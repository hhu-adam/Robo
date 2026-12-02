#!/usr/bin/env bash
# Bring every .i18n/xx/Game.po into a canonical form:
# - for the languages listed in Game.lean: sync with template/Game.pot
#   (same entries in the same order as the template, new entries untranslated,
#   removed ones kept as obsolete "#~" entries; translations are never changed),
# - for all files: no line wrapping (strings are only broken at "\n")
#   and one source reference per line.
# Run it after `lake build` has regenerated Game.pot (e.g. after a merge).
# Running it again on a normalized file changes nothing.
set -euo pipefail

cd "$(dirname "$0")"
shopt -s nullglob

languages=$(sed -n 's/^Languages //p' ../Game.lean | tr -d '"')

for po in [a-z][a-z]/Game.po; do
  lang=${po%%/*}
  if [[ -f template/Game.pot && " $languages " == *" $lang "* ]]; then
    msgmerge --quiet --no-fuzzy-matching --no-wrap "$po" template/Game.pot -o "$po"
  fi
  msgcat --no-wrap -w 1 "$po" -o "$po"
  echo "normalized $po"
done
