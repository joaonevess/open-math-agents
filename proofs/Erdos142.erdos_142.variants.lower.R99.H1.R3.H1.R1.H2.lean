import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1

namespace A9E142Quart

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

lemma eq_zero_of_dvd_small {N e : ℤ} (hN : 0 < N) (h : N ∣ e) (h1 : -N < e) (h2 : e < N) :
    e = 0 := by
  obtain ⟨c, hc⟩ := h
  rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
  · nlinarith [mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hN.le]
  · subst hc0; simp [hc]
  · nlinarith [mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ c by omega) hN.le]

lemma no_int_ap {k : ℕ} (hk : 1 < k) {B : Set ℕ} (hB : B.IsAPOfLengthFree k) (w : ℕ → ℕ)
    (hw : ∀ i, i < k → w i ∈ B) (δ : ℤ) (hδ : δ ≠ 0)
    (hlin : ∀ i, i < k → (w i : ℤ) = w 0 + i * δ) : False := by
  rw [apFree_iff hk] at hB
  apply hB
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = -δ := ⟨(-δ).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨w (k - 1), e, by omega, fun i hi => ?_⟩
    have h1 := hlin (k - 1) (by omega)
    have h2 := hlin (k - 1 - i) (by omega)
    have hc : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - i := by omega
    have hc' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have h3 : ((w (k - 1) + i * e : ℕ) : ℤ) = (w (k - 1 - i) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, he, h1, h2, hc, hc']
      ring
    have h4 : w (k - 1) + i * e = w (k - 1 - i) := by exact_mod_cast h3
    rw [h4]
    exact hw (k - 1 - i) (by omega)
  · obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = δ := ⟨δ.toNat, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨w 0, e, by omega, fun i hi => ?_⟩
    have h2 := hlin i hi
    have h3 : ((w 0 + i * e : ℕ) : ℤ) = (w i : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, he, h2]
    have h4 : w 0 + i * e = w i := by exact_mod_cast h3
    rw [h4]
    exact hw i hi

end A9E142Quart

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R3_H1_R1.H2 := by
  intro k N t hk hN A hcover hfree
  classical
  have ht : 0 < t := by
    obtain ⟨i, _⟩ := hcover 1 ⟨le_refl 1, hN⟩
    exact Fin.pos i
  have hcov' : ∀ y : ℕ, ∃ i : Fin t, 1 ≤ y → y ≤ N → y ∈ A i := by
    intro y
    by_cases h : 1 ≤ y ∧ y ≤ N
    · obtain ⟨i, hi⟩ := hcover y ⟨h.1, h.2⟩
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨⟨0, ht⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ι hι using hcov'
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℕ, v = fun ρ => if ρ % N = 0 then N else ρ % N := ⟨_, rfl⟩
  have hvb : ∀ ρ, 1 ≤ v ρ ∧ v ρ ≤ N := by
    intro ρ
    rw [hv]
    have := Nat.mod_lt ρ hN
    dsimp only
    split_ifs with h <;> omega
  have hvm : ∀ ρ, v ρ % N = ρ % N := by
    intro ρ
    rw [hv]
    dsimp only
    split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_mod _ _
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℕ, q = fun y => 4 * (y - 1) / N := ⟨_, rfl⟩
  have hqv : ∀ y, q y = 4 * (y - 1) / N := fun y => by rw [hq]
  have hq4 : ∀ ρ, q (v ρ) < 4 := by
    intro ρ
    rw [hqv]
    apply Nat.div_lt_of_lt_mul
    have := hvb ρ
    omega
  have hquart : ∀ y, N * q y ≤ 4 * (y - 1) ∧ 4 * (y - 1) < N * q y + N := by
    intro y
    rw [hqv]
    have h1 := Nat.div_add_mod (4 * (y - 1)) N
    have h2 := Nat.mod_lt (4 * (y - 1)) hN
    constructor <;> omega
  let c : ℕ → Fin (4 * t) := fun ρ => ⟨4 * (ι (v ρ)).val + min (q (v ρ)) 3, by
    have := (ι (v ρ)).isLt
    omega⟩
  have hdec : ∀ ρ ρ', c ρ = c ρ' → ι (v ρ) = ι (v ρ') ∧ q (v ρ) = q (v ρ') := by
    intro ρ ρ' h
    have e := congrArg Fin.val h
    have e' : 4 * (ι (v ρ)).val + min (q (v ρ)) 3 = 4 * (ι (v ρ')).val + min (q (v ρ')) 3 := e
    have h1 := hq4 ρ
    have h2 := hq4 ρ'
    exact ⟨Fin.ext (by omega), by omega⟩
  refine ⟨c, ?_⟩
  intro x hx d hd hd0
  by_contra hall
  push_neg at hall
  have hall' : ∀ j, j < k → c ((x + j * d) % N) = c x := fun j hj => hall ⟨j, hj⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, w = fun j => v ((x + j * d) % N) := ⟨_, rfl⟩
  have hwj : ∀ j, w j = v ((x + j * d) % N) := fun j => by rw [hw]
  have hcol : ∀ j, j < k → ι (w j) = ι (v x) ∧ q (w j) = q (v x) := by
    intro j hj
    rw [hwj]
    exact hdec _ _ (hall' j hj)
  have hwb : ∀ j, 1 ≤ w j ∧ w j ≤ N := fun j => by rw [hwj]; exact hvb _
  have hmemw : ∀ j, j < k → w j ∈ A (ι (v x)) := by
    intro j hj
    have h := hι (w j) (hwb j).1 (hwb j).2
    rw [(hcol j hj).1] at h
    exact h
  have hcong : ∀ j, (N : ℤ) ∣ ((x : ℤ) + j * d) - (w j : ℤ) := by
    intro j
    have hm : w j ≡ x + j * d [MOD N] := by
      show w j % N = (x + j * d) % N
      rw [hwj, hvm, Nat.mod_mod]
    have := (Nat.modEq_iff_dvd.mp hm)
    push_cast at this
    exact this
  have hband : ∀ j, j < k → (N : ℤ) * q (v x) ≤ 4 * ((w j : ℤ) - 1) ∧
      4 * ((w j : ℤ) - 1) < (N : ℤ) * q (v x) + N := by
    intro j hj
    have h := hquart (w j)
    rw [(hcol j hj).2] at h
    have hb := hwb j
    have e : ((w j - 1 : ℕ) : ℤ) = (w j : ℤ) - 1 := by omega
    constructor
    · have := h.1
      rw [← e]
      exact_mod_cast this
    · have := h.2
      rw [← e]
      exact_mod_cast this
  have hNpos : (0 : ℤ) < N := by exact_mod_cast hN
  have hdiff : ∀ j, j + 1 < k →
      (N : ℤ) ∣ (((w (j + 1) : ℤ) - w j) - d) ∧
        -(N : ℤ) < 4 * ((w (j + 1) : ℤ) - w j) ∧ 4 * ((w (j + 1) : ℤ) - w j) < N := by
    intro j hj
    have c1 := hcong (j + 1)
    have c0 := hcong j
    have b1 := hband (j + 1) hj
    have b0 := hband j (by omega)
    refine ⟨?_, by linarith, by linarith⟩
    have := dvd_sub c0 c1
    have e : (x : ℤ) + j * d - w j - ((x : ℤ) + ((j + 1 : ℕ) : ℤ) * d - w (j + 1)) =
        ((w (j + 1) : ℤ) - w j) - d := by push_cast; ring
    rw [e] at this
    exact this
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = (w 1 : ℤ) - w 0 := ⟨_, rfl⟩
  have hd1 : (N : ℤ) ∣ (((w 1 : ℤ) - w 0) - d) ∧
      -(N : ℤ) < 4 * ((w 1 : ℤ) - w 0) ∧ 4 * ((w 1 : ℤ) - w 0) < N := hdiff 0 (by omega)
  have hstep : ∀ j, j + 1 < k → (w (j + 1) : ℤ) - w j = δ := by
    intro j hj
    have hj' := hdiff j hj
    have hz := A9E142Quart.eq_zero_of_dvd_small hNpos
      (e := ((w (j + 1) : ℤ) - w j) - ((w 1 : ℤ) - w 0))
      (by
        have := dvd_sub hj'.1 hd1.1
        have e : (w (j + 1) : ℤ) - w j - d - ((w 1 : ℤ) - w 0 - d) =
            ((w (j + 1) : ℤ) - w j) - ((w 1 : ℤ) - w 0) := by ring
        rw [e] at this
        exact this)
      (by linarith [hd1.2.1, hd1.2.2, hj'.2.1, hj'.2.2])
      (by linarith [hd1.2.1, hd1.2.2, hj'.2.1, hj'.2.2])
    rw [hδ]
    linarith
  have hδ0 : δ ≠ 0 := by
    intro h0
    have hdvd : (N : ℤ) ∣ (d : ℤ) := by
      have := hd1.1
      have e : (w 1 : ℤ) - w 0 - d = -(d : ℤ) := by
        rw [← hδ, h0]; ring
      rw [e, dvd_neg] at this
      exact this
    have hdN : (d : ℤ) < N := by exact_mod_cast hd
    have := A9E142Quart.eq_zero_of_dvd_small hNpos hdvd (by omega) hdN
    exact hd0 (by exact_mod_cast this)
  have hlin : ∀ j, j < k → (w j : ℤ) = w 0 + j * δ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hstep j hj
      have h2 := ih (by omega)
      push_cast
      linear_combination h1 + h2
  exact A9E142Quart.no_int_ap (by omega) (hfree (ι (v x))) w hmemw δ hδ0 hlin
