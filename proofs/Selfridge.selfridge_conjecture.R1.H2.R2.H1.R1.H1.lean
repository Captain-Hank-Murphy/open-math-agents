import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p h hp h2 _ hc
  exact absurd hc ((by decide +kernel : ∀ p < 301, p.Prime → p ≠ 2 →
    ¬ 2 ^ (p - 1) ≡ 1 [MOD p ^ 3]) p (by omega) hp h2)
