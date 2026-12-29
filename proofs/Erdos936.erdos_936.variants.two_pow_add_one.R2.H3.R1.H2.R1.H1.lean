import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1_H2_R1

-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1_H2_R1.H1 := by
  intro bound hbound
  refine Filter.eventually_atTop.mpr ⟨1, fun exponent hexp _ _ h354 _ hfac => ?_⟩
  have hle := hfac 354689 (Nat.mem_primeFactors.mpr ⟨by norm_num, h354, by omega⟩)
  omega
