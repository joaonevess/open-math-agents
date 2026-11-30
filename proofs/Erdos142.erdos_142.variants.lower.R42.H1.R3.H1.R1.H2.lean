import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R1

open Erdos142

namespace A9E142Tile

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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma block_card_le {k : ℕ} (hk : 1 < k) (B : Finset ℕ) (s M : ℕ)
    (hB : ∀ x ∈ B, s ≤ x ∧ x < s + M) (hf : (B : Set ℕ).IsAPOfLengthFree k) :
    B.card ≤ r k M := by
  classical
  have hinj : Set.InjOn (fun x : ℕ => x + 1 - s) (B : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hB x hx
    have h2 := hB y hy
    have hxy' : x + 1 - s = y + 1 - s := hxy
    omega
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_r
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have h1 := hB x hx
    simp only [Finset.mem_Icc]
    omega
  · rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, e, he, hall⟩
    apply hf
    obtain ⟨x0, hx0, hx0e⟩ := Finset.mem_image.mp (hall 0 (by omega))
    have hb0 := hB x0 hx0
    have hx0e' : x0 + 1 - s = a + 0 * e := hx0e
    refine ⟨a + s - 1, e, he, fun t ht => ?_⟩
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hall t ht)
    have hb := hB x hx
    have hxe' : x + 1 - s = a + t * e := hxe
    have hx' : x = a + s - 1 + t * e := by omega
    rw [← hx']
    exact hx

lemma inv_le_of_pow_le {i x : ℕ} (h : 2 ^ i ≤ x) : (x : ℝ)⁻¹ ≤ 1 / (2 : ℝ) ^ i := by
  have hR : (2 : ℝ) ^ i ≤ x := by exact_mod_cast h
  rw [one_div]
  exact inv_anti₀ (by positivity) hR

lemma level_bound {k : ℕ} (hk : 1 < k) (U : Finset ℕ) (hfree : (U : Set ℕ).IsAPOfLengthFree k)
    (i m : ℕ) (hm : m ≤ i) (hU : ∀ x ∈ U, 2 ^ i ≤ x ∧ x < 2 ^ (i + 1)) :
    ∑ x ∈ U, (x : ℝ)⁻¹ ≤ (r k (2 ^ m) : ℝ) / (2 : ℝ) ^ m := by
  classical
  have hpow : 2 ^ i = 2 ^ (i - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hpow1 : 2 ^ (i + 1) = 2 ^ (i + 1 - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hpow2 : 2 ^ (i + 1 - m) = 2 * 2 ^ (i - m) := by
    rw [show i + 1 - m = (i - m) + 1 by omega, pow_succ]; ring
  have hMpos : 0 < 2 ^ m := by positivity
  have hmaps : ∀ x ∈ U, x / 2 ^ m ∈ Finset.Ico (2 ^ (i - m)) (2 ^ (i + 1 - m)) := by
    intro x hx
    have h := hU x hx
    rw [Finset.mem_Ico]
    constructor
    · rw [Nat.le_div_iff_mul_le hMpos]
      rw [← hpow]; exact h.1
    · rw [Nat.div_lt_iff_lt_mul hMpos]
      rw [← hpow1]; exact h.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ b ∈ Finset.Ico (2 ^ (i - m)) (2 ^ (i + 1 - m)),
        ∑ x ∈ U.filter (fun x => x / 2 ^ m = b), (x : ℝ)⁻¹
      ≤ ∑ b ∈ Finset.Ico (2 ^ (i - m)) (2 ^ (i + 1 - m)),
          (r k (2 ^ m) : ℝ) * (1 / (2 : ℝ) ^ i) := by
        apply Finset.sum_le_sum
        intro b _
        have hblock : ∀ x ∈ U.filter (fun x => x / 2 ^ m = b),
            2 ^ m * b ≤ x ∧ x < 2 ^ m * b + 2 ^ m := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have h1 := Nat.div_add_mod x (2 ^ m)
          have h2 := Nat.mod_lt x hMpos
          rw [hx.2] at h1
          omega
        have hbf : ((U.filter (fun x => x / 2 ^ m = b) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
          intro t ht
          apply hfree t
          intro y hy
          exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp (ht hy))).1
        have hcard := block_card_le hk _ (2 ^ m * b) (2 ^ m) hblock hbf
        calc ∑ x ∈ U.filter (fun x => x / 2 ^ m = b), (x : ℝ)⁻¹
            ≤ ∑ x ∈ U.filter (fun x => x / 2 ^ m = b), 1 / (2 : ℝ) ^ i := by
              apply Finset.sum_le_sum
              intro x hx
              exact inv_le_of_pow_le (hU x (Finset.mem_filter.mp hx).1).1
          _ = ((U.filter (fun x => x / 2 ^ m = b)).card : ℝ) * (1 / (2 : ℝ) ^ i) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r k (2 ^ m) : ℝ) * (1 / (2 : ℝ) ^ i) := by
              gcongr
    _ = ((Finset.Ico (2 ^ (i - m)) (2 ^ (i + 1 - m))).card : ℝ) *
          ((r k (2 ^ m) : ℝ) * (1 / (2 : ℝ) ^ i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (r k (2 ^ m) : ℝ) / (2 : ℝ) ^ m := by
        have hc : (Finset.Ico (2 ^ (i - m)) (2 ^ (i + 1 - m))).card = 2 ^ (i - m) := by
          rw [Nat.card_Ico, hpow2]; omega
        rw [hc]
        have hR : (2 : ℝ) ^ i = (2 : ℝ) ^ (i - m) * (2 : ℝ) ^ m := by
          rw [← pow_add]; congr 1; omega
        rw [hR]
        push_cast
        field_simp
        try ring

end A9E142Tile

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R1.H2 := by
  intro k hk S hS
  classical
  refine ⟨S.sup id + 1, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x : ℕ => 2 ≤ x)]
  have hlow : ∑ x ∈ S.filter (fun x : ℕ => ¬ 2 ≤ x), (x : ℝ)⁻¹ ≤ 1 := by
    calc ∑ x ∈ S.filter (fun x : ℕ => ¬ 2 ≤ x), (x : ℝ)⁻¹
        ≤ ∑ x ∈ Finset.range 2, (x : ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_range]
            omega
          · intro x _ _
            positivity
      _ = 1 := by simp [Finset.sum_range_succ]
  have hhigh : ∑ x ∈ S.filter (fun x : ℕ => 2 ≤ x), (x : ℝ)⁻¹ ≤
      ∑ j ∈ Finset.range (S.sup id + 1),
        (2 : ℝ) ^ j * ((r k (2 ^ (2 ^ j)) : ℝ) / (2 : ℝ) ^ (2 ^ j : ℕ)) := by
    obtain ⟨T, hT⟩ : ∃ T, T = S.filter (fun x : ℕ => 2 ≤ x) := ⟨_, rfl⟩
    rw [← hT]
    have hmemT : ∀ x ∈ T, x ∈ S ∧ 2 ≤ x := by
      intro x hx; rw [hT, Finset.mem_filter] at hx; exact hx
    have hmaps : ∀ x ∈ T, Nat.log 2 (Nat.log 2 x) ∈ Finset.range (S.sup id + 1) := by
      intro x hx
      have h1 : x ≤ S.sup id := Finset.le_sup (f := id) (hmemT x hx).1
      have h2 := Nat.log_le_self 2 x
      have h3 := Nat.log_le_self 2 (Nat.log 2 x)
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum
    intro j _
    have hmaps2 : ∀ x ∈ T.filter (fun x => Nat.log 2 (Nat.log 2 x) = j),
        Nat.log 2 x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx2 := (hmemT x hx.1).2
      have hpos : 0 < Nat.log 2 x := Nat.log_pos (by norm_num) hx2
      have h1 := Nat.pow_log_le_self 2 (x := Nat.log 2 x) (by omega)
      have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Nat.log 2 x)
      rw [hx.2] at h1 h2
      rw [Finset.mem_Ico]
      exact ⟨h1, h2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
    calc ∑ i ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ∑ x ∈ (T.filter (fun x => Nat.log 2 (Nat.log 2 x) = j)).filter
            (fun x => Nat.log 2 x = i), (x : ℝ)⁻¹
        ≤ ∑ i ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (r k (2 ^ (2 ^ j)) : ℝ) / (2 : ℝ) ^ (2 ^ j : ℕ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_Ico] at hi
          refine A9E142Tile.level_bound (by omega) _ ?_ i (2 ^ j) hi.1 ?_
          · intro t ht
            apply hS t
            intro y hy
            have := Finset.mem_coe.mp (ht hy)
            rw [Finset.mem_filter, Finset.mem_filter] at this
            exact Finset.mem_coe.mpr (hmemT y this.1.1).1
          · intro x hx
            rw [Finset.mem_filter, Finset.mem_filter] at hx
            have hx2 := (hmemT x hx.1.1).2
            have h1 := Nat.pow_log_le_self 2 (x := x) (by omega)
            have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
            rw [hx.2] at h1 h2
            exact ⟨h1, h2⟩
      _ = (2 : ℝ) ^ j * ((r k (2 ^ (2 ^ j)) : ℝ) / (2 : ℝ) ^ (2 ^ j : ℕ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          congr 1
          have : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
          rw [this]
          norm_num
  linarith
