import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1

namespace A7E1206

open scoped Classical

lemma key_sorted (g : ℕ → ℕ) (hg : StrictMono g)
    (H : ∀ i j k l : ℕ, i < k → k ≤ l → l < j → g i + g j ≠ g k + g l)
    (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l) (h : g i + g j = g k + g l) :
    i = k ∧ j = l := by
  rcases lt_trichotomy i k with hik | hik | hik
  · have h1 : g i < g k := hg hik
    have h2 : g l < g j := by omega
    have h3 : l < j := hg.lt_iff_lt.mp h2
    exact absurd h (H i j k l hik hkl h3)
  · subst hik
    refine ⟨rfl, hg.injective (by omega)⟩
  · have h1 : g k < g i := hg hik
    have h2 : g j < g l := by omega
    have h3 : j < l := hg.lt_iff_lt.mp h2
    exact absurd h.symm (H k l i j hik hij h3)

lemma key (g : ℕ → ℕ) (hg : StrictMono g)
    (H : ∀ i j k l : ℕ, i < k → k ≤ l → l < j → g i + g j ≠ g k + g l)
    (i j k l : ℕ) (h : g i + g j = g k + g l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases le_total i j with hij | hij <;> rcases le_total k l with hkl | hkl
  · exact Or.inl (key_sorted g hg H i j k l hij hkl h)
  · obtain ⟨h1, h2⟩ := key_sorted g hg H i j l k hij hkl (by omega)
    exact Or.inr ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := key_sorted g hg H j i k l hij hkl (by omega)
    exact Or.inr ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := key_sorted g hg H j i l k hij hkl (by omega)
    exact Or.inl ⟨h2, h1⟩

theorem step : OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.H1 := by
  rintro ⟨f, hf, hS, K, K₀, hK, hgrow⟩
  have hg : StrictMono (fun x => f x ^ 3) := fun a b hab =>
    Nat.pow_lt_pow_left (hf hab) (by norm_num)
  refine ⟨Set.range f, ?_, ?_⟩
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ c ⟨k, rfl⟩ d ⟨l, rfl⟩ h
    rcases key (fun x => f x ^ 3) hg hS i j k l h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  · refine ⟨K, K * K₀ + 1, hK, fun N hN => ?_⟩
    set q := (N + K - 1) / K with hq
    have hdm := Nat.div_add_mod (N + K - 1) K
    have hmod : (N + K - 1) % K < K := Nat.mod_lt _ (by omega)
    have hKq : N ≤ K * q := by
      rw [hq]
      omega
    have hlt : ∀ k, k < q → f k < N := by
      intro k hk
      have h1 : K * (k + 1) ≤ K * q := Nat.mul_le_mul_left K hk
      have h2 : K * k + K ≤ N + K - 1 := by
        have : K * (k + 1) = K * k + K := by ring
        rw [hq] at h1
        omega
      rcases le_or_gt K₀ k with hk0 | hk0
      · have := hgrow k hk0
        omega
      · have h3 : f k < f K₀ := hf hk0
        have h4 := hgrow K₀ le_rfl
        omega
    have hsub : (Finset.range q).image f ⊆ (Finset.range N).filter (· ∈ Set.range f) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt k (Finset.mem_range.mp hk), k, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_range] at hcard
    exact hKq.trans (Nat.mul_le_mul_left K hcard)

end A7E1206

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R1.H1 := A7E1206.step
