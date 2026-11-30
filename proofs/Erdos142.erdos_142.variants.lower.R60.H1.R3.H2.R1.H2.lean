import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1

open Erdos142

namespace A9E142Shear

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end A9E142Shear

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R1.H2 := by
  intro k N hk B hB hfree
  classical
  rw [A9E142Shear.apFree_iff (by omega)] at hfree
  obtain ⟨K, hK⟩ : ∃ K, K = k - 1 := ⟨_, rfl⟩
  have hkK : k = K + 1 := by omega
  rw [← hK]
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + K * p.2, p.2)
  have hφ : Function.Injective φ := by
    intro p q h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact Prod.ext (by omega) h2
  refine ⟨(B ×ˢ Finset.Icc 1 N).image φ, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨b, y⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hb, hy⟩ := Finset.mem_product.mp hp
    have hb' := Finset.mem_Icc.mp (hB hb)
    have hy' := Finset.mem_Icc.mp hy
    have hmul : K * y ≤ K * N := Nat.mul_le_mul_left _ hy'.2
    have hkN : k * N = N + K * N := by rw [hkK]; ring
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hy⟩
    · show 1 ≤ b + K * y
      omega
    · show b + K * y ≤ k * N
      omega
  · rw [Finset.card_image_of_injective _ hφ, Finset.card_product, Nat.card_Icc]
    simp [mul_comm]
  · intro x y d hd hxy hall
    apply hfree
    obtain ⟨⟨b0, y0⟩, hp0, he0⟩ := Finset.mem_image.mp hxy
    simp only [φ, Prod.mk.injEq] at he0
    obtain ⟨hx0, hy0⟩ := he0
    have hterm : ∀ i < K, ∃ b ∈ B, b + K * (y + d) = x + i * d := by
      intro i hi
      obtain ⟨⟨b, y'⟩, hp, he⟩ := Finset.mem_image.mp (hall i hi)
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨hx', hy'⟩ := he
      refine ⟨b, (Finset.mem_product.mp hp).1, ?_⟩
      rw [← hy', hx']
    obtain ⟨a, haB, ha⟩ := hterm 0 (by omega)
    refine ⟨a, d, hd, fun i hi => ?_⟩
    by_cases hik : i < K
    · obtain ⟨b, hbB, hb⟩ := hterm i hik
      have hba : b = a + i * d := by
        omega
      rw [← hba]; exact hbB
    · have hi' : i = K := by omega
      have hb0 : b0 = a + i * d := by
        rw [hi']
        have e1 : K * (y + d) = K * y + K * d := by ring
        rw [e1] at ha
        rw [hy0] at hx0
        omega
      rw [← hb0]; exact (Finset.mem_product.mp hp0).1
