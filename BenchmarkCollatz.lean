import PureCollatz

namespace CollatzBenchmark
open PureCollatz

/-- Certificat noyau (0 axiome) : pour m = 4 (16 classes), au moins 14/16 (87.5%) descendent -/
theorem collatz_mod16_coverage_certified :
    14 ≤ countDescendingClasses 4 := by
  decide

/-- Certificat noyau (0 axiome) : pour m = 6 (64 classes), au moins 54/64 (84.3%) descendent -/
theorem collatz_mod64_coverage_certified :
    54 ≤ countDescendingClasses 6 := by
  decide

/-- Application directe à un entier géant congru à 3 mod 16 (2^200 + 3) :
    le noyau certifie sa descente stricte en 4 étapes sans calculer la trajectoire ! -/
theorem giant_number_descent_certified :
    terrasIter 4 (2 ^ 200 + 3) < 2 ^ 200 + 3 := by
  apply terras_universal_modular_descent
  · have hle : 4 ≤ 200 := by decide
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hle) (Nat.le_add_right (2 ^ 200) 3)
  · decide

/-- Audit exact de couverture jusqu'à 4096 classes modulaires (m = 4, 6, 8, 10, 12)
#eval countDescendingClasses 4
#eval countDescendingClasses 6
#eval countDescendingClasses 8
#eval countDescendingClasses 10
#eval countDescendingClasses 12

#print axioms collatz_mod16_coverage_certified
#print axioms collatz_mod64_coverage_certified
#print axioms giant_number_descent_certified

end CollatzBenchmark
