import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1

theorem OMA.solution : OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1.H1 := by
  intro p h _ hm
  exact .inl ((by decide +kernel : ∀ p < 301, p.Prime → p ^ 2 ∣ 3 ^ (p - 1) - 1 → p = 11)
    p (by omega) hm.1 hm.sq_dvd_pow_sub_one)
