import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1

open Erdos142

namespace A9E142Cyc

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

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma uniq (j : ℕ) (x y : ℤ) (hx1 : -(2:ℤ) ^ j < x) (hx2 : x < 2 ^ j)
    (hy1 : -(2:ℤ) ^ j < y) (hy2 : y < 2 ^ j)
    (hxy : (x : ZMod (2 ^ (j + 1))) = (y : ZMod (2 ^ (j + 1)))) : x = y := by
  have h0 : ((x - y : ℤ) : ZMod (2 ^ (j + 1))) = 0 := by push_cast; rw [hxy]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨c, hc⟩ := h0
  push_cast at hc
  have hQ : (0:ℤ) < 2 ^ j := by positivity
  have h2 : (2:ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [h2] at hc
  rcases lt_trichotomy c 0 with h | h | h
  · nlinarith [mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hQ.le]
  · subst h; linarith
  · nlinarith [mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ c by omega) hQ.le]

end A9E142Cyc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R3_H2_R1.H1 := by
  intro k j hk
  classical
  obtain ⟨S, hS, hfree, hcard⟩ := A9E142Cyc.exists_maximizer (by omega : 1 < k) (2 ^ j)
  have hPM : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  have hPpos : 0 < 2 ^ j := by positivity
  refine ⟨S.image (fun n : ℕ => (n : ZMod (2 ^ (j + 1)))), ?_, ?_⟩
  · have hinj : Set.InjOn (fun n : ℕ => (n : ZMod (2 ^ (j + 1)))) (S : Set ℕ) := by
      intro x hx y hy hxy
      have hxy' : (x : ZMod (2 ^ (j + 1))) = (y : ZMod (2 ^ (j + 1))) := hxy
      rw [ZMod.natCast_eq_natCast_iff'] at hxy'
      have hx' := Finset.mem_Icc.mp (hS (Finset.mem_coe.mp hx))
      have hy' := Finset.mem_Icc.mp (hS (Finset.mem_coe.mp hy))
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy'
      exact hxy'
    rw [Finset.card_image_of_injOn hinj]
    exact hcard.le
  · rintro ⟨a, d, hd, hall⟩
    have hex : ∀ i : ℕ, ∃ x : ℕ, i < k →
        x ∈ S ∧ ((x : ℕ) : ZMod (2 ^ (j + 1))) = a + i • d := by
      intro i
      by_cases hi : i < k
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hall ⟨i, hi⟩)
        exact ⟨x, fun _ => ⟨hx, hxe⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose s hs using hex
    have hbd : ∀ i, i < k → (1:ℤ) ≤ s i ∧ (s i : ℤ) ≤ 2 ^ j := by
      intro i hi
      have h := Finset.mem_Icc.mp (hS (hs i hi).1)
      constructor
      · exact_mod_cast h.1
      · exact_mod_cast h.2
    have hdiff : ∀ i, i + 1 < k →
        (((s (i + 1) : ℤ) - (s i : ℤ) : ℤ) : ZMod (2 ^ (j + 1))) = d := by
      intro i hi
      have h1 := (hs (i + 1) hi).2
      have h0 := (hs i (by omega)).2
      push_cast
      rw [h1, h0, succ_nsmul]
      abel
    have hd0 : (((s 1 : ℤ) - (s 0 : ℤ) : ℤ) : ZMod (2 ^ (j + 1))) = d := hdiff 0 (by omega)
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = (s 1 : ℤ) - (s 0 : ℤ) := ⟨_, rfl⟩
    have hstep : ∀ i, i + 1 < k → (s (i + 1) : ℤ) - (s i : ℤ) = δ := by
      intro i hi
      have b1 := hbd (i + 1) hi
      have b0 := hbd i (by omega)
      have c1 := hbd 1 (by omega)
      have c0 := hbd 0 (by omega)
      apply A9E142Cyc.uniq j
      · linarith
      · linarith
      · rw [hδ]; linarith
      · rw [hδ]; linarith
      · rw [hdiff i hi, hδ, hd0]
    have hlin : ∀ i, i < k → (s i : ℤ) = s 0 + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := hstep i hi
        have h2 := ih (by omega)
        push_cast
        linear_combination h1 + h2
    have hδ0 : δ ≠ 0 := by
      intro h0
      apply hd
      rw [← hd0, ← hδ, h0, Int.cast_zero]
    rw [A9E142Cyc.apFree_iff (by omega)] at hfree
    apply hfree
    rcases lt_or_gt_of_ne hδ0 with hneg | hpos
    · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = -δ := ⟨(-δ).toNat, Int.toNat_of_nonneg (by omega)⟩
      refine ⟨s (k - 1), e, by omega, fun i hi => ?_⟩
      have h1 := hlin (k - 1) (by omega)
      have h2 := hlin (k - 1 - i) (by omega)
      have hc : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
      have hc' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h3 : ((s (k - 1) + i * e : ℕ) : ℤ) = (s (k - 1 - i) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, he, h1, h2, hc, hc']
        ring
      have h4 : s (k - 1) + i * e = s (k - 1 - i) := by exact_mod_cast h3
      rw [h4]
      exact (hs (k - 1 - i) (by omega)).1
    · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = δ := ⟨δ.toNat, Int.toNat_of_nonneg (by omega)⟩
      refine ⟨s 0, e, by omega, fun i hi => ?_⟩
      have h2 := hlin i hi
      have h3 : ((s 0 + i * e : ℕ) : ℤ) = (s i : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, he, h2]
      have h4 : s 0 + i * e = s i := by exact_mod_cast h3
      rw [h4]
      exact (hs i hi).1
