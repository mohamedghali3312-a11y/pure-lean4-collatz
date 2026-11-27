namespace PureCollatz

/-- Étape accélérée de Collatz (opérateur de Terras) -/
def terrasStep (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

/-- Itération m fois de l'opérateur de Terras -/
def terrasIter : Nat → Nat → Nat
  | 0, n => n
  | m + 1, n => terrasIter m (terrasStep n)

/-- Compteur du nombre d'étapes impaires sur m itérations -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, n =>
    let inc := if n % 2 == 1 then 1 else 0
    inc + oddCount m (terrasStep n)

/-- Lemme 1 (Pas élémentaire affine) :
    Pour m ≥ 1, T(2^(m+1) * q + r) = 2^m * (3^(r % 2) * q) + T(r) -/
theorem terrasStep_affine (m q r : Nat) :
    terrasStep (2 ^ (m + 1) * q + r) =
      2 ^ m * ((if r % 2 == 1 then 3 else 1) * q) + terrasStep r := by
  unfold terrasStep
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hmod : (2 ^ (m + 1) * q + r) % 2 = r % 2 := by
    rw [hpow, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_left]
  by_cases hr : (r % 2 == 0) = true
  · have hr0 : r % 2 = 0 := by simpa using hr
    have hr1 : (r % 2 == 1) = false := by simp [hr0]
    have hfull0 : (2 ^ (m + 1) * q + r) % 2 = 0 := by rw [hmod, hr0]
    simp [hr0, hr1, hfull0]
    rw [hpow, Nat.mul_assoc]
    exact Nat.mul_add_div (by decide) (2 ^ m * q) r
  · have hr_ne0 : r % 2 ≠ 0 := by
      intro h0
      apply hr
      simp [h0]
    have hlt2 : r % 2 < 2 := Nat.mod_lt r (by decide)
    have hr1_val : r % 2 = 1 := by omega
    have hr1 : (r % 2 == 1) = true := by simp [hr1_val]
    have hfull_ne0 : ((2 ^ (m + 1) * q + r) % 2 == 0) = false := by
      simp [hmod, hr1_val]
    simp [hr, hr1, hfull_ne0]
    rw [hpow]
    have hnum : 3 * (2 * 2 ^ m * q + r) + 1 = 2 * (2 ^ m * (3 * q)) + (3 * r + 1) := by
      have h_assoc : 3 * (2 * 2 ^ m * q) = 2 * (2 ^ m * (3 * q)) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        ac_rfl
      omega
    rw [hnum]
    exact Nat.mul_add_div (by decide) (2 ^ m * (3 * q)) (3 * r + 1)

/-- 2. THÉORÈME DE LINÉARITÉ AFFINE DE TERRAS :
    Pour tout m, q, r : T^m(2^m * q + r) = 3^(oddCount m r) * q + T^m(r) -/
theorem terras_affine_linearity : ∀ (m q r : Nat),
    terrasIter m (2 ^ m * q + r) = 3 ^ (oddCount m r) * q + terrasIter m r
  | 0, q, r => by
    simp [terrasIter, oddCount]
  | m + 1, q, r => by
    unfold terrasIter oddCount
    rw [terrasStep_affine]
    let c := if r % 2 == 1 then 3 else 1
    rw [terras_affine_linearity m (c * q) (terrasStep r)]
    have hpow3 : 3 ^ ((if r % 2 == 1 then 1 else 0) + oddCount m (terrasStep r)) =
        3 ^ (oddCount m (terrasStep r)) * c := by
      by_cases hodd : (r % 2 == 1) = true
      · simp [c, hodd, Nat.add_comm, Nat.pow_succ]
      · simp [c, hodd]
    rw [hpow3, Nat.mul_assoc]

/-- 3. CRITÈRE UNIVERSEL DE DESCENTE PAR CLASSE MODULAIRE -/
theorem terras_class_strict_descent {m r : Nat}
    (hslope : 3 ^ (oddCount m r) < 2 ^ m)
    (hrem : terrasIter m r ≤ r)
    (q : Nat) (hq : 1 ≤ q) :
    terrasIter m (2 ^ m * q + r) < 2 ^ m * q + r := by
  rw [terras_affine_linearity]
  have hmul : 3 ^ (oddCount m r) * q < 2 ^ m * q :=
    Nat.mul_lt_mul_of_pos_right hslope (by omega)
  omega

/-- 4. TEST BOOLÉEN EXÉCUTABLE D'UN RÉSIDU DESCENDANT MODULO 2^m -/
def isDescendingResidue (m r : Nat) : Bool :=
  decide (3 ^ (oddCount m r) < 2 ^ m) && decide (terrasIter m r ≤ r)

/-- 5. THÉORÈME DE COUVERTURE INFINIE :
    Si isDescendingResidue m (n % 2^m) = true et n ≥ 2^m, alors T^m(n) < n -/
theorem terras_universal_modular_descent {m n : Nat}
    (hn_ge : 2 ^ m ≤ n)
    (hres : isDescendingResidue m (n % 2 ^ m) = true) :
    terrasIter m n < n := by
  unfold isDescendingResidue at hres
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
  rcases hres with ⟨hslope, hrem⟩
  have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hq_ge1 : 1 ≤ n / 2 ^ m := (Nat.le_div_iff_mul_le hpow_pos).mpr (by simpa using hn_ge)
  have hdecomp : 2 ^ m * (n / 2 ^ m) + n % 2 ^ m = n := Nat.div_add_mod n (2 ^ m)
  rw [← hdecomp]
  exact terras_class_strict_descent hslope hrem (n / 2 ^ m) hq_ge1

/-- 6. AUDIT GLOBAL DES 2^m CLASSES DE CONGRUENCES -/
def countDescendingAux (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let hit := if isDescendingResidue m k then 1 else 0
    hit + countDescendingAux m k

def countDescendingClasses (m : Nat) : Nat :=
  countDescendingAux m (2 ^ m)

#print axioms terrasStep_affine
#print axioms terras_affine_linearity
#print axioms terras_class_strict_descent
#print axioms terras_universal_modular_descent

end PureCollatz
