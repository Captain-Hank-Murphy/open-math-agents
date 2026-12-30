import OMAStatements.S_oeis_a267876_c2

/-!
Proof for oeis-a267876-c2 (Rule 233). Known result: see F. C. Munoz, https://zenodo.org/records/24552741.
An earlier Lean proof is in https://github.com/lefttosolve2/open-math-agents/issues/222789 by @sandervdneut-afk.

Idea: under Rule 233 a cell with two ON cells on one side (itself included) stays ON, so from row 1 on
every cell at distance at least 2 from the centre is ON. Row 4 is entirely ON by a check of three cells,
and an ON row stays ON. So for n >= 4 the number a(n) has 2n+1 digits 1, and
a(n+1) = 100 a(n) + 11.
-/

open PowerSeries
open OMA.S_oeis_a267876_c2

namespace OMA.P_oeis_a267876_c2

lemma far (t : ℕ) : ∀ i : ℤ, 2 ≤ i ∨ i ≤ -2 → state (t + 1) i = true := by
  induction t with
  | zero =>
    intro i hi
    have h1 : i - 1 ≠ 0 := by omega
    have h2 : i ≠ 0 := by omega
    have h3 : i + 1 ≠ 0 := by omega
    simp only [state, h1, h2, h3, decide_false]
    decide
  | succ t ih =>
    intro i hi
    rw [state, ih i hi]
    rcases hi with hi | hi
    · rw [ih (i + 1) (by omega)]
      cases state (t + 1) (i - 1) <;> decide
    · rw [ih (i - 1) (by omega)]
      cases state (t + 1) (i + 1) <;> decide

lemma full (t : ℕ) : ∀ i : ℤ, state (t + 4) i = true := by
  induction t with
  | zero =>
    intro i
    by_cases h : 2 ≤ i ∨ i ≤ -2
    · exact far 3 i h
    · have h' : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases h' with rfl | rfl | rfl <;> decide +kernel
  | succ t ih =>
    intro i
    rw [show t + 1 + 4 = (t + 4) + 1 by omega, state, ih, ih, ih]
    decide

lemma a_sum (t : ℕ) : a (t + 4) = ∑ j ∈ Finset.range (2 * (t + 4) + 1), 10 ^ j := by
  rw [← Finset.sum_range_reflect]
  unfold a
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [if_pos (full t _)]
  congr 1

/-- Two more digits 1 at the right end. -/
lemma a_step (t : ℕ) : a (t + 5) = 100 * a (t + 4) + 11 := by
  rw [show t + 5 = (t + 1) + 4 by omega, a_sum, a_sum,
    show 2 * (t + 1 + 4) + 1 = 2 * (t + 4) + 1 + 1 + 1 by omega,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero]
  rw [Finset.sum_congr rfl fun k _ => show 10 ^ k * 10 * 10 = 100 * 10 ^ k by ring]
  ring

lemma rec_shift (t : ℕ) : (a (t + 6) : ℤ) = 101 * a (t + 5) - 100 * a (t + 4) := by
  have h1 : (a (t + 6) : ℤ) = 100 * a (t + 5) + 11 := by exact_mod_cast a_step (t + 1)
  have h2 : (a (t + 5) : ℤ) = 100 * a (t + 4) + 11 := by exact_mod_cast a_step t
  linarith

lemma a0 : a 0 = 1 := by decide +kernel
lemma a1 : a 1 = 0 := by decide +kernel
lemma a2 : a 2 = 10101 := by decide +kernel
lemma a3 : a 3 = 1110111 := by decide +kernel
lemma a4 : a 4 = 111111111 := by decide +kernel
lemma a5 : a 5 = 11111111111 := by decide +kernel

lemma gf_expand (f : ℤ⟦X⟧) :
    f * ((1 - X) * (1 - 100 * X)) = f - C (101 : ℤ) * (f * X) + C (100 : ℤ) * (f * X ^ 2) := by
  have h1 : (C (101 : ℤ) : ℤ⟦X⟧) = 101 := map_ofNat C 101
  have h2 : (C (100 : ℤ) : ℤ⟦X⟧) = 100 := map_ofNat C 100
  rw [h1, h2]; ring

lemma num_eq : (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : ℤ⟦X⟧) = 1 - C (101 : ℤ) * X + C (10201 : ℤ) * X ^ 2 + C (89910 : ℤ) * X ^ 3 - C (100000 : ℤ) * X ^ 5 := by
  simp only [map_ofNat]

theorem result :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 101 * a (n - 1) - 100 * a (n - 2)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 100 * X)) = (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 6 := ⟨n - 6, by omega⟩
    exact rec_shift t
  · rw [gf_expand, num_eq]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X, coeff_mk]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | t
    · simp [a0]
    · simp [coeff_succ_mul_X, a0, a1]
    · simp [coeff_succ_mul_X, a0, a1, a2]
    · simp [coeff_succ_mul_X, a1, a2, a3]
    · simp [coeff_succ_mul_X, a2, a3, a4]
    · simp [coeff_succ_mul_X, a3, a4, a5]
    · have h := rec_shift t
      rw [coeff_succ_mul_X, coeff_mk, if_pos (by omega), show t + 6 - 2 = t + 4 by omega]
      simp only [show t + 6 ≠ 0 by omega, show t + 6 ≠ 1 by omega, show t + 6 ≠ 2 by omega,
        show t + 6 ≠ 3 by omega, show t + 6 ≠ 5 by omega, if_false]
      linarith

end OMA.P_oeis_a267876_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a267876_c2.main :=
  OMA.P_oeis_a267876_c2.result
