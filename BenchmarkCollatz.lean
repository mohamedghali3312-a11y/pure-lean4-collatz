import PureCollatz

namespace CollatzBenchmark
open PureCollatz

/-- Certificat noyau (0 axiome) : pour m = 4 (16 classes), 13/16 (81.25%) descendent à l'infini -/
theorem collatz_mod16_coverage_certified :
    countDescendingClasses 4 = 13 := by
  decide

/-- Certificat noyau (0 axiome) : pour m = 6 (64 classes), 56/64 (87.50%) descendent à l'infini -/
theorem collatz_mod64_coverage_certified :
    countDescendingClasses 6 = 56 := by
  decide

/-- Application directe à un entier géant de 100 chiffres congru à 3 mod 16 :
    le noyau certifie sa descente stricte en 4 étapes sans même calculer sa trajectoire ! -/
theorem giant_number_descent_certified :
    terrasIter 4 (2 ^ 300 + 3) < 2 ^ 300 + 3 := by
  apply terras_universal_modular_descent
  · have hle : 4 ≤ 300 := by decide
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hle) (Nat.le_add_right (2 ^ 300) 3)
  · decide

-- Audit natif jusqu'à 4096 classes modulaires (m = 8, 10, 12)
#eval countDescendingClasses 8
#eval countDescendingClasses 10
#eval countDescendingClasses 12

#print axioms collatz_mod16_coverage_certified
#print axioms collatz_mod64_coverage_certified
#print axioms giant_number_descent_certified

end CollatzBenchmark
