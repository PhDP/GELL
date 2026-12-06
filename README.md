<p align="center">
  <img src="./logo-gell-600.png"/>
</p>

# Genes to Ecosystems Lean Library

An experiment in how to build a library of theorems for biodiversity research
(evolutionary theory & genetics & theoretical ecology).

## How to Build & Play with the Code

Install [Elan (the Lean 4 version manager)](https://github.com/leanprover/elan)
with

    $ curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

Then in the **GELL** project folder (*lake* is Lean's build system):

    $ lake exe cache get
    $ lake build

Since Mathlib is pinned to the revision GELL is tested against (see
*lakefile.lean*), `lake update` would move it to the latest Mathlib, which may
not build.

Visual Studio Code + the Lean 4 Extension is recommended.

## License

Like [Mathlib](https://github.com/leanprover-community/mathlib4/) we adopt the
liberal Apache License (see *LICENSE.txt*, oh it's such a great read).
