import OMAStatements.S_oeis_a267882_c2

/-!
Proof for oeis-a267882-c2 (Rule 233). Known result: see F. C. Munoz, https://zenodo.org/records/24552741.
An earlier Lean proof is in https://github.com/lefttosolve2/open-math-agents/issues/222798 by @sandervdneut-afk.

Idea: under Rule 233 a cell with two ON cells on one side (itself included) stays ON, so from row 1 on
every cell at distance at least 2 from the centre is ON. Row 4 is entirely ON by a check of three cells,
and an ON row stays ON. So row n has 2n+1 ON cells for n >= 4, and a(n) = n^2 + 2n - 5 for n >= 3.
-/

open PowerSeries
open OMA.S_oeis_a267882_c2

namespace OMA.P_oeis_a267882_c2

lemma far (t : ℕ) : ∀ i : ℤ, 2 ≤ i ∨ i ≤ -2 → row (t + 1) i = true := by
  induction t with
  | zero =>
    intro i hi
    have h1 : i - 1 ≠ 0 := by omega
    have h2 : i ≠ 0 := by omega
    have h3 : i + 1 ≠ 0 := by omega
    simp only [row, h1, h2, h3, decide_false]
    decide
  | succ t ih =>
    intro i hi
    rw [row, ih i hi]
    rcases hi with hi | hi
    · rw [ih (i + 1) (by omega)]
      cases row (t + 1) (i - 1) <;> decide
    · rw [ih (i - 1) (by omega)]
      cases row (t + 1) (i + 1) <;> decide

lemma full (t : ℕ) : ∀ i : ℤ, row (t + 4) i = true := by
  induction t with
  | zero =>
    intro i
    by_cases h : 2 ≤ i ∨ i ≤ -2
    · exact far 3 i h
    · have h' : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases h' with rfl | rfl | rfl <;> decide +kernel
  | succ t ih =>
    intro i
    rw [show t + 1 + 4 = (t + 4) + 1 by omega, row, ih, ih, ih]
    decide

lemma on_full (t : ℕ) : on (t + 4) = 2 * t + 9 := by
  unfold on
  rw [Finset.sum_congr rfl fun k _ => if_pos (full t _)]
  simp; ring

lemma a_step (t : ℕ) : a (t + 4) = a (t + 3) + (2 * t + 9) := by
  unfold a
  rw [show t + 4 + 1 = (t + 3 + 1) + 1 by omega, Finset.sum_range_succ, on_full]

lemma a0 : a 0 = 1 := by decide +kernel
lemma a1 : a 1 = 1 := by decide +kernel
lemma a2 : a 2 = 4 := by decide +kernel
lemma a3 : a 3 = 10 := by decide +kernel

/-- a(n) = n^2 + 2 n - 5 for n >= 3. -/
lemma a_closed (t : ℕ) : a (t + 3) = t ^ 2 + 8 * t + 10 := by
  induction t with
  | zero => exact a3
  | succ t ih => rw [show t + 1 + 3 = t + 4 by omega, a_step, ih]; ring

lemma a_closedZ (t : ℕ) : (a (t + 3) : ℤ) = t ^ 2 + 8 * t + 10 := by exact_mod_cast a_closed t

lemma rec_shift (t : ℕ) :
    (a (t + 6) : ℤ) = 3 * a (t + 5) - 3 * a (t + 4) + a (t + 3) := by
  have h1 := a_closedZ (t + 3)
  have h2 := a_closedZ (t + 2)
  have h3 := a_closedZ (t + 1)
  have h4 := a_closedZ t
  push_cast at h1 h2 h3
  rw [show t + 6 = t + 3 + 3 by omega, show t + 5 = t + 2 + 3 by omega,
    show t + 4 = t + 1 + 3 by omega, h1, h2, h3, h4]
  ring

lemma gf_expand (f : ℤ⟦X⟧) :
    f * (1 - X) ^ 3 = f - C (3 : ℤ) * (f * X) + C (3 : ℤ) * (f * X ^ 2) - f * X ^ 3 := by
  have h1 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
  rw [h1]; ring

lemma num_eq : (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : ℤ⟦X⟧) = 1 - C (2 : ℤ) * X + C (4 : ℤ) * X ^ 2 - X ^ 5 := by
  simp only [map_ofNat]

lemma gf : mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 := by
  have a4 : a 4 = 19 := a_closed 1
  have a5 : a 5 = 30 := a_closed 2
  rw [gf_expand, num_eq]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X, coeff_mk]
  simp only [coeff_mul_X_pow', coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | t
  · simp [a0]
  · simp [coeff_succ_mul_X, a0, a1]
  · simp [coeff_succ_mul_X, a0, a1, a2]
  · simp [coeff_succ_mul_X, a0, a1, a2, a3]
  · simp [coeff_succ_mul_X, a1, a2, a3, a4]
  · simp [coeff_succ_mul_X, a2, a3, a4, a5]
  · have h := rec_shift t
    rw [coeff_succ_mul_X, coeff_mk, if_pos (by omega), if_pos (by omega),
      show t + 6 - 2 = t + 4 by omega, show t + 6 - 3 = t + 3 by omega]
    simp only [show t + 6 ≠ 0 by omega, show t + 6 ≠ 1 by omega, show t + 6 ≠ 2 by omega,
      show t + 6 ≠ 5 by omega, if_false]
    linarith

lemma egf_expand (f : ℚ⟦X⟧) :
    f * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 =
      f * X ^ 2 + C (3 : ℚ) * (f * X) - C (5 : ℚ) * f + C (1 / 2 : ℚ) * X ^ 2 + C (3 : ℚ) * X + C (6 : ℚ) := by
  have h3 : (C (3 : ℚ) : ℚ⟦X⟧) = 3 := map_ofNat C 3
  have h5 : (C (5 : ℚ) : ℚ⟦X⟧) = 5 := map_ofNat C 5
  have h6 : (C (6 : ℚ) : ℚ⟦X⟧) = 6 := map_ofNat C 6
  rw [h3, h5, h6]; ring

lemma egf : mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) =
    PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 := by
  rw [egf_expand]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_mk]
  simp only [coeff_mul_X_pow']
  rcases n with _ | _ | _ | t
  · simp [a0, coeff_exp]; norm_num
  · simp [coeff_succ_mul_X, a1, coeff_exp]; norm_num
  · simp [coeff_succ_mul_X, a2, coeff_exp, Nat.factorial]; norm_num
  · have h : (a (t + 3) : ℚ) = t ^ 2 + 8 * t + 10 := by exact_mod_cast a_closed t
    have hf : (Nat.factorial (t + 1) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (Nat.factorial (t + 2) : ℚ) = (t + 2) * Nat.factorial (t + 1) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (Nat.factorial (t + 3) : ℚ) = (t + 3) * ((t + 2) * Nat.factorial (t + 1)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, h2]; push_cast; ring
    rw [coeff_succ_mul_X, if_pos (by omega), show t + 3 - 2 = t + 1 by omega]
    simp only [show t + 3 ≠ 0 by omega, show t + 3 ≠ 1 by omega, show t + 3 ≠ 2 by omega, if_false,
      coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, h, h2, h3]
    have e2 : (t + 2 : ℚ) ≠ 0 := by positivity
    have e3 : (t + 3 : ℚ) ≠ 0 := by positivity
    field_simp
    ring

theorem result :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 ∧
    PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) =
      PowerSeries.exp ℚ * (X ^ 2 + 3 * X - 5) + C (1 / 2 : ℚ) * X ^ 2 + 3 * X + 6 := by
  refine ⟨fun n hn => ?_, gf, egf⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 6 := ⟨n - 6, by omega⟩
  exact rec_shift t

end OMA.P_oeis_a267882_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267882_c2.main :=
  OMA.P_oeis_a267882_c2.result
