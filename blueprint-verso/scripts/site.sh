#!/usr/bin/env bash

set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
packages_dir="$(jq -er '.packagesDir // ".lake/packages"' "$root/lake-manifest.json")"
packages_root="$(cd "$root/$packages_dir" && pwd)"
output="$root/_out/site"
book_output="$root/_out/book"
profile="${2:-release}"

case "$profile" in
  dev|release)
    ;;
  *)
    echo "invalid Blueprint profile '$profile'; expected dev or release" >&2
    exit 2
    ;;
esac

export BLUEPRINT_PROFILE="$profile"

if command -v lake >/dev/null 2>&1; then
  lake_cmd="$(command -v lake)"
elif [[ -x "$HOME/.elan/bin/lake" ]]; then
  lake_cmd="$HOME/.elan/bin/lake"
else
  echo "lake is not available on PATH or under \$HOME/.elan/bin" >&2
  exit 127
fi

build_library() {
  cd "$root"
  echo "Reusing the checked production-library artifacts..."
  "$lake_cmd" --no-build build @FABL/FABL
  echo "Building the Blueprint modules..."
  "$lake_cmd" build @/FABLBlueprint
}

validate_site() {
  local manifest="$output/html-multi/-verso-data/blueprint-manifest.json"

  if ! command -v jq >/dev/null 2>&1; then
    echo "jq is required to validate the generated Blueprint" >&2
    exit 127
  fi

  jq -e '
    [.previews[] | select(.targetKind == "block" and .facet == "statement")] as $blocks
    | [$blocks[] | select(any(.tags[]; startswith("section-1-")))] as $chapter1
    | [$blocks[] | select(any(.tags[]; startswith("section-2-")))] as $chapter2
    | [$blocks[] | select(any(.tags[]; startswith("section-3-")))] as $chapter3
    | [$blocks[] | select(any(.tags[]; startswith("section-4-")))] as $chapter4
    | [$blocks[] | select(any(.tags[]; startswith("section-5-")))] as $chapter5
    | [$blocks[] | select(any(.tags[]; startswith("section-6-")))] as $chapter6
    | [$blocks[] | select(any(.tags[]; startswith("section-7-")))] as $chapter7
    | [$blocks[] | select(any(.tags[]; startswith("section-8-")))] as $chapter8
    | [$blocks[] | select(any(.tags[]; startswith("section-9-")))] as $chapter9
    | [$blocks[] | .codeData.external.decls[]?] as $decls
    | [.previews[] | select(.targetKind == "leanDecl")] as $leanDecls
    | .graphs[0] as $graph
    | (.vbpInternalSchemaVersion == 3)
      and (($blocks | length) == 790)
      and (($chapter1 | length) == 43)
      and (($chapter2 | length) == 80)
      and (($chapter3 | length) == 64)
      and (($chapter4 | length) == 45)
      and (($chapter5 | length) == 108)
      and (($chapter6 | length) == 116)
      and (($chapter7 | length) == 104)
      and (($chapter8 | length) == 129)
      and (($chapter9 | length) == 101)
      and (all($blocks[];
        ([.tags[]
          | select(startswith("section-1-") or startswith("section-2-")
            or startswith("section-3-") or startswith("section-4-")
            or startswith("section-5-") or startswith("section-6-")
            or startswith("section-7-") or startswith("section-8-")
            or startswith("section-9-"))]
          | length) == 1))
      and ((.previews | length) == (($blocks | length) + ($leanDecls | length)))
      and (($leanDecls | length) == ($decls | length))
      and (([$blocks[].leanCodePreviewKeys[]] | length) == ($decls | length))
      and (([$blocks[].leanCodePreviewKeys[]] | unique | length) == ($decls | length))
      and (([$blocks[].leanCodePreviewKeys[]] | sort) == ([$leanDecls[].key] | sort))
      and (([$decls[].canonical] | unique | length) == ($decls | length))
      and (all($decls[];
        .present == true
        and .provedStatus == "proved"
        and (.render | has("ok"))))
      and (all($blocks[]; (.tags | length) > 0 and .sourceLocation.ok == true))
      and (([$blocks[] | select(.tags | index("support"))] | length) == 296)
      and (([$blocks[] | select((.tags | index("support")) == null)] | length) == 494)
      and (([$chapter1[] | select(.tags | index("support"))] | length) == 9)
      and (([$chapter2[] | select(.tags | index("support"))] | length) == 16)
      and (([$chapter3[] | select(.tags | index("support"))] | length) == 21)
      and (([$chapter4[] | select(.tags | index("support"))] | length) == 8)
      and (([$chapter5[] | select(.tags | index("support"))] | length) == 59)
      and (([$chapter6[] | select(.tags | index("support"))] | length) == 52)
      and (([$chapter7[] | select(.tags | index("support"))] | length) == 37)
      and (([$chapter8[] | select(.tags | index("support"))] | length) == 46)
      and (([$chapter9[] | select(.tags | index("support"))] | length) == 48)
      and (([$chapter1[] | .codeData.external.decls | length] | add) == 112)
      and (([$chapter2[] | .codeData.external.decls | length] | add) == 246)
      and (([$chapter3[] | .codeData.external.decls | length] | add) == 419)
      and (([$chapter4[] | .codeData.external.decls | length] | add) == 360)
      and (([$chapter5[] | .codeData.external.decls | length] | add) == 502)
      and (([$chapter6[] | .codeData.external.decls | length] | add) == 1022)
      and (([$chapter7[] | .codeData.external.decls | length] | add) == 690)
      and (([$chapter8[] | .codeData.external.decls | length] | add) == 883)
      and (([$chapter9[] | .codeData.external.decls | length] | add) == 1101)
      and (([$blocks[] | .statementUses | length] | add) == 1659)
      and (([$chapter1[] | .statementUses | length] | add) == 62)
      and (([$chapter2[] | .statementUses | length] | add) == 187)
      and (([$chapter3[] | .statementUses | length] | add) == 172)
      and (([$chapter4[] | .statementUses | length] | add) == 111)
      and (([$chapter5[] | .statementUses | length] | add) == 259)
      and (([$chapter6[] | .statementUses | length] | add) == 314)
      and (([$chapter7[] | .statementUses | length] | add) == 197)
      and (([$chapter8[] | .statementUses | length] | add) == 198)
      and (([$chapter9[] | .statementUses | length] | add) == 159)
      and (([$blocks[] | .proofUses | length] | add) == 0)
      and (([$blocks[] | .uses | length] | add) == 1659)
      and (([$blocks[] | .usedBy | length] | add) == 1659)
      and ((.graphs | length) == 1)
      and (($graph.nodes | length) == 790)
      and (([$graph.nodes[].label] | unique | length) == 790)
      and (([$graph.nodes[].previewKey] | unique | length) == 790)
      and (($graph.edges | length) == 1659)
      and (($graph.groups
        | map({key: .label, value: (.children | length)})
        | from_entries) == {
          "«fabl-chapter-1»": 43,
          "«fabl-chapter-2»": 80,
          "«fabl-chapter-3»": 64,
          "«fabl-chapter-4»": 45,
          "«fabl-chapter-5»": 108,
          "«fabl-chapter-6»": 116,
          "«fabl-chapter-7»": 104,
          "«fabl-chapter-8»": 129,
          "«fabl-chapter-9»": 101
        })
      and (all($graph.groups[]; .declared == true))
      and (([$graph.nodes[].parent]
        | group_by(.)
        | map({key: .[0], value: length})
        | from_entries) == {
          "«fabl-chapter-1»": 43,
          "«fabl-chapter-2»": 80,
          "«fabl-chapter-3»": 64,
          "«fabl-chapter-4»": 45,
          "«fabl-chapter-5»": 108,
          "«fabl-chapter-6»": 116,
          "«fabl-chapter-7»": 104,
          "«fabl-chapter-8»": 129,
          "«fabl-chapter-9»": 101
        })
      and (([$graph.variants[].key] | sort) == [
        "full",
        "group",
        "parent:«fabl-chapter-1»",
        "parent:«fabl-chapter-2»",
        "parent:«fabl-chapter-3»",
        "parent:«fabl-chapter-4»",
        "parent:«fabl-chapter-5»",
        "parent:«fabl-chapter-6»",
        "parent:«fabl-chapter-7»",
        "parent:«fabl-chapter-8»",
        "parent:«fabl-chapter-9»"
      ])
      and (all($graph.variants[]; .options.direction == "LR"))
      and (all($graph.edges[]; .axes == ["statement"]))
      and (all($graph.nodes[];
        .warnings.leanOnlyNoStatement == false
        and .warnings.missingExternalDecl == false
        and .warnings.unknownRef == false))
      and (all($chapter1[];
        .key as $key
        | any($graph.nodes[];
            .previewKey == $key
            and .statementStatus == "formalized"
            and .proofStatus == "formalizedWithAncestors")))
      and (all($chapter2[];
        .key as $key
        | any($graph.nodes[];
            .previewKey == $key
            and .statementStatus == "formalized"
            and .proofStatus == "formalizedWithAncestors")))
      and (all($blocks[];
        .key as $key
        | (.codeData.external.decls | length) as $associated
        | any($graph.nodes[];
            .previewKey == $key
            and (if $associated > 0 then
              .statementStatus == "formalized"
              and (.proofStatus == "formalized"
                or .proofStatus == "formalizedWithAncestors")
            else
              ((.statementStatus == "ready" and .proofStatus == "ready")
                or (.statementStatus == "blocked" and .proofStatus == "none"))
            end))))
  ' "$manifest" >/dev/null || {
    echo "generated Blueprint failed the coverage, declaration-link, or status checks" >&2
    exit 1
  }

  "$lake_cmd" exe vbp check --site "$output" >/dev/null
}

build_site() {
  build_library
  echo "Rendering Blueprint HTML..."
  rm -rf -- "$output/html-multi"
  export FABL_SOURCE_REVISION="${GITHUB_SHA:-$(git -C "$root/.." rev-parse HEAD)}"
  export PROBABILITY_APPROXIMATION_SOURCE_REVISION="$(
    git -C "$packages_root/ProbabilityApproximation" rev-parse HEAD
  )"
  export MATHLIB_SOURCE_REVISION="$(
    git -C "$packages_root/mathlib" rev-parse HEAD
  )"
  "$lake_cmd" lean FABLBlueprintMain.lean -- --run FABLBlueprintMain.lean --output "$output"
  test -f "$output/html-multi/index.html"
  test -f "$output/html-multi/-verso-data/blueprint-manifest.json"
  test -f "$output/html-multi/-verso-data/blueprint-html-cache.json"
  validate_site
}

build_pdf() {
  build_library
  echo "Rendering the book PDF..."
  "$lake_cmd" lean FABLBookMain.lean -- --run FABLBookMain.lean \
    --output "$book_output" --without-html-multi --pdf
  test -f "$book_output/pdf/main.pdf"
  mkdir -p "$output/pdf"
  cp "$book_output/pdf/main.pdf" "$output/pdf/main.pdf"
}

case "${1:-build}" in
  build)
    build_site
    ;;
  serve)
    build_site
    exec python3 -m http.server --directory "$output/html-multi" "${PORT:-8000}"
    ;;
  pdf)
    build_pdf
    ;;
  *)
    echo "usage: $0 [build|serve|pdf] [release|dev]" >&2
    exit 2
    ;;
esac
