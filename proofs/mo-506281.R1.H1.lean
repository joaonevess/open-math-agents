import OMAReductions.R_mo_506281_R1

open Classical in
theorem OMA.solution : OMA.R_mo_506281_R1.H1 := by
  intro n p hp hp3 hw hna
  have hn0 : n ≠ 0 := (Nat.Weird.pos hw).ne'
  have hex : ∃ d, d ∣ n ∧ d.Weird := ⟨n, dvd_rfl, hw⟩
  have hd : Nat.find hex ∣ n ∧ (Nat.find hex).Weird := Nat.find_spec hex
  have hmin : ∀ t, t < Nat.find hex → ¬ (t ∣ n ∧ t.Weird) := fun t ht => Nat.find_min hex ht
  have hd0 : Nat.find hex ≠ 0 := (Nat.Weird.pos hd.2).ne'
  refine ⟨Nat.find hex, hd.1, ?_, hd.2, ?_⟩
  · have hpn : p ∣ n := dvd_trans (dvd_pow_self p (by norm_num)) hp3
    have hnp0 : n / p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos).ne'
    have hnd : ¬ Nat.find hex ∣ n / p := by
      intro hdiv
      exact hna (hd.2.1.of_dvd hdiv hnp0)
    have h3 : 3 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hp3
    have hle := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hd0 hn0).mpr hd.1)
    have hge : n.factorization p ≤ (Nat.find hex).factorization p := by
      by_contra hlt
      push_neg at hlt
      apply hnd
      rw [← Nat.factorization_le_iff_dvd hd0 hnp0]
      refine Finsupp.le_def.mpr fun q => ?_
      rw [Nat.factorization_div hpn, hp.factorization, Finsupp.tsub_apply]
      by_cases hq : q = p
      · subst hq
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]
        have := hle q
        omega
    exact (hp.pow_dvd_iff_le_factorization hd0).mpr (by omega)
  · intro t ht htw
    obtain ⟨htd, htlt⟩ := Nat.mem_properDivisors.mp ht
    exact hmin t htlt ⟨dvd_trans htd hd.1, htw⟩
