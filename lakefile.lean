import Lake
open Lake DSL

package «traat» {
  -- add any package configuration options here
}

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Traat» {
  -- add any library configuration options here
}
