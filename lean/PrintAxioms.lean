-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MagnonLaws

/-!
Type checks and axiom printouts of both compared public paper statements in `MagnonLaws.Paper`,
plus the compiled non-vacuity witness `MagnonLaws.Witnesses.antiperiodicFloquet_nonempty`.
Every statement depends solely on Lean's three standard axioms:
`propext`, `Classical.choice`, and `Quot.sound`.
-/

#check @MagnonLaws.Paper.theorem_4_part2_strict_threshold
#print axioms MagnonLaws.Paper.theorem_4_part2_strict_threshold
#check @MagnonLaws.Paper.theorem_4_part2_sharpness
#print axioms MagnonLaws.Paper.theorem_4_part2_sharpness

#check @MagnonLaws.Witnesses.antiperiodicFloquet_nonempty
#print axioms MagnonLaws.Witnesses.antiperiodicFloquet_nonempty
