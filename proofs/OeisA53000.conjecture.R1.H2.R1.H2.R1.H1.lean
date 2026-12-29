import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA53000_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi _
  have h : ∀ a < 142, ∀ b < 142, 1 < 142 * a + b → ¬ 142 * a + b ∣ 400000301 := by decide +kernel
  refine ⟨400000301, Nat.prime_def_le_sqrt.2 ⟨by omega, fun m h2 hm hd => ?_⟩, by omega, by omega⟩
  have := Nat.le_sqrt.1 hm
  have : m < 20164 := by nlinarith
  exact h (m / 142) (by omega) (m % 142) (by omega) (by omega) (by rwa [Nat.div_add_mod])
