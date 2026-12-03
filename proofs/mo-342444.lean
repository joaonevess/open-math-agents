import OMAStatements.S_mo_342444

namespace ZetaAux

theorem key (S : Finset ℤ) (h0 : (0:ℤ) ∈ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, b - a ∈ S ∨ c - b ∈ S ∨ a - c ∈ S) :
    ∃ g n : ℤ, ∀ x : ℤ, x ∈ S ↔ ∃ k : ℤ, |k| ≤ n ∧ x = k * g := by
  by_cases hP : ∃ x ∈ S, 0 < x
  · obtain ⟨x0, hx0, hx0p⟩ := hP
    have hPne : (S.filter (fun x => 0 < x)).Nonempty := ⟨x0, Finset.mem_filter.2 ⟨hx0, hx0p⟩⟩
    obtain ⟨g, hgS, hgpos, hgmin⟩ : ∃ g ∈ S, 0 < g ∧ ∀ x ∈ S, 0 < x → g ≤ x := by
      refine ⟨(S.filter (fun x => 0 < x)).min' hPne, ?_⟩
      have hm := Finset.min'_mem _ hPne
      rw [Finset.mem_filter] at hm
      exact ⟨hm.1, hm.2, fun x hx hxp => Finset.min'_le _ x (Finset.mem_filter.2 ⟨hx, hxp⟩)⟩
    obtain ⟨M, hMS, hMmax⟩ : ∃ M ∈ S, ∀ x ∈ S, x ≤ M :=
      ⟨S.max' ⟨0, h0⟩, Finset.max'_mem _ _, fun x hx => Finset.le_max' _ x hx⟩
    have hMpos : 0 < M := lt_of_lt_of_le hgpos (hMmax g hgS)
    have hstep : ∀ x ∈ S, g < x → x - g ∈ S := by
      intro x hx hgx
      rcases h3 x hx g hgS (-M) (hneg M hMS) with h | h | h
      · have := hneg _ h
        simpa using this
      · exfalso
        have := hMmax _ (hneg _ h)
        linarith
      · exfalso
        have := hMmax _ h
        linarith
    have hmult : ∀ k : ℕ, ∀ x ∈ S, 0 < x → x ≤ k → ∃ j : ℕ, x = j * g := by
      intro k
      induction k with
      | zero => intro x hx hxp hxk; exfalso; simp at hxk; omega
      | succ k ih =>
        intro x hx hxp hxk
        by_cases hxg : x = g
        · exact ⟨1, by simp [hxg]⟩
        · have hgx : g < x := lt_of_le_of_ne (hgmin x hx hxp) (Ne.symm hxg)
          obtain ⟨j, hj⟩ := ih (x - g) (hstep x hx hgx) (by linarith) (by push_cast at hxk; linarith)
          exact ⟨j + 1, by push_cast; linarith⟩
    have hmult' : ∀ x ∈ S, 0 < x → ∃ j : ℕ, x = j * g := fun x hx hxp =>
      hmult x.toNat x hx hxp (by omega)
    obtain ⟨N, hN⟩ := hmult' M hMS hMpos
    have hdown : ∀ i : ℕ, i ≤ N → ((N - i : ℕ) : ℤ) * g ∈ S := by
      intro i
      induction i with
      | zero => intro _; simpa [← hN] using hMS
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        by_cases hm : N - i = 1
        · have : N - (i+1) = 0 := by omega
          rw [this]; simpa using h0
        · have hm2 : 2 ≤ N - i := by omega
          have hgt : g < ((N - i : ℕ) : ℤ) * g := by
            have : (2:ℤ) ≤ ((N - i : ℕ) : ℤ) := by exact_mod_cast hm2
            nlinarith
          have h2 := hstep _ h1 hgt
          have h' : ((N - (i+1) : ℕ) : ℤ) = ((N - i : ℕ) : ℤ) - 1 := by
            have : N - (i+1) + 1 = N - i := by omega
            have h'' : ((N - (i+1) : ℕ) : ℤ) + 1 = ((N - i : ℕ) : ℤ) := by exact_mod_cast this
            linarith
          rw [h']
          have e : (((N - i : ℕ) : ℤ) - 1) * g = ((N - i : ℕ) : ℤ) * g - g := by ring
          rw [e]; exact h2
    have hbound : ∀ y ∈ S, 0 ≤ y → ∃ j : ℕ, y = j * g ∧ (j:ℤ) ≤ N := by
      intro y hy hy0
      rcases hy0.eq_or_lt with h | h
      · exact ⟨0, by simp [← h], by positivity⟩
      · obtain ⟨j, hj⟩ := hmult' y hy h
        refine ⟨j, hj, ?_⟩
        have h1 := hMmax y hy
        rw [hN, hj] at h1
        exact le_of_mul_le_mul_right h1 hgpos
    have hnat : ∀ j : ℕ, (j:ℤ) ≤ N → (j:ℤ) * g ∈ S := by
      intro j hj
      have hjN : j ≤ N := by exact_mod_cast hj
      have h1 := hdown (N - j) (by omega)
      have e : N - (N - j) = j := by omega
      rw [e] at h1
      exact h1
    refine ⟨g, N, fun x => ⟨fun hx => ?_, fun ⟨k, hk, hxk⟩ => ?_⟩⟩
    · rcases le_or_gt 0 x with hx0 | hx0
      · obtain ⟨j, hj, hjN⟩ := hbound x hx hx0
        refine ⟨j, ?_, hj⟩
        rw [abs_of_nonneg (by positivity)]; exact hjN
      · obtain ⟨j, hj, hjN⟩ := hbound (-x) (hneg x hx) (by linarith)
        refine ⟨-(j:ℤ), ?_, by linarith⟩
        rw [abs_neg, abs_of_nonneg (by positivity)]; exact hjN
    · rcases le_or_gt 0 k with hk0 | hk0
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        rw [hxk]
        rw [abs_of_nonneg hk0] at hk
        exact hnat j hk
      · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk0.le)
        have hjN : (j:ℤ) ≤ N := by
          rw [← hj]; rw [abs_of_neg hk0] at hk; exact hk
        have h2 := hneg _ (hnat j hjN)
        have e : x = -((j:ℤ) * g) := by
          rw [hxk, show k = -(j:ℤ) by omega]; ring
        rw [e]; exact h2
  · have hP' : ∀ x ∈ S, x ≤ 0 := fun x hx => not_lt.1 (fun h => hP ⟨x, hx, h⟩)
    refine ⟨0, 0, fun x => ⟨fun hx => ?_, fun ⟨k, hk, hxk⟩ => ?_⟩⟩
    · refine ⟨0, by simp, ?_⟩
      have h1 := hP' x hx
      have h2 := hP' (-x) (hneg x hx)
      simp
      omega
    · have hk0 : k = 0 := by
        have := abs_nonneg k
        have h1 : |k| = 0 := le_antisymm hk this
        simpa using h1
      rw [hxk, hk0]; simpa using h0

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_342444.main := by
  intro S h0 hneg h3
  exact ZetaAux.key S h0 hneg h3
