module

public import Rupert.Coordinates

@[expose] public section

namespace SnubCube

noncomputable abbrev cbrt (x : ℝ) : ℝ := x ^ (1/3 : ℝ)

/-- tribonacci constant-/
noncomputable def trib : ℝ :=
  (1 + cbrt (19 + 3 * √33) + cbrt (19 - 3 * √33) ) / 3

noncomputable def snub_cube : Fin 24 → ℝ³ :=
 ![ !₂[      -1,  1/trib,    trib],
    !₂[       1, -1/trib,    trib],
    !₂[       1,  1/trib,   -trib],
    !₂[      -1, -1/trib,   -trib],

    !₂[ -1/trib,    trib,       1],
    !₂[  1/trib,   -trib,       1],
    !₂[  1/trib,    trib,      -1],
    !₂[ -1/trib,   -trib,      -1],

    !₂[   -trib,       1,  1/trib],
    !₂[    trib,      -1,  1/trib],
    !₂[    trib,       1, -1/trib],
    !₂[   -trib,      -1, -1/trib],

    !₂[       1,   -trib, -1/trib],
    !₂[      -1,    trib, -1/trib],
    !₂[      -1,   -trib,  1/trib],
    !₂[      -1,    trib,  1/trib],

    !₂[  1/trib,      -1,   -trib],
    !₂[ -1/trib,       1,   -trib],
    !₂[ -1/trib,      -1,    trib],
    !₂[  1/trib,       1,    trib],

    !₂[     trib, -1/trib,     -1],
    !₂[    -trib,  1/trib,     -1],
    !₂[    -trib, -1/trib,      1],
    !₂[     trib,  1/trib,      1]
  ]

noncomputable def solid : Set ℝ³ := convexHull ℝ (Set.range snub_cube)

proof_wanted rupert : ¬ IsRupert solid
