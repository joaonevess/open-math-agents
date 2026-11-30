import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1_H2_R1

namespace A7E359

lemma grow (A : ℕ → ℕ) (hA : Erdos359.IsGoodFor A 1) (i : ℕ) : i + 1 ≤ A i := by
  induction i with
  | zero => rw [hA.1]
  | succ i ih =>
    have := hA.2.1 (show i < i + 1 by omega)
    omega

lemma block (A : ℕ → ℕ) (hA : Erdos359.IsGoodFor A 1) (m : ℕ) (hm : 1 ≤ m) :
    ∃ a b, a ≤ b ∧ ∑ i ∈ Finset.Icc a b, A i = m := by
  classical
  have hex : ∃ j, m < A (j + 1) := ⟨m, by have := grow A hA (m + 1); omega⟩
  set j := Nat.find hex with hjdef
  have hj : m < A (j + 1) := Nat.find_spec hex
  have hjle : A j ≤ m := by
    by_cases h0 : j = 0
    · rw [h0, hA.1]
      exact hm
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this
      omega
  rcases eq_or_lt_of_le hjle with h | h
  · exact ⟨j, j, le_rfl, by simp [h]⟩
  · have hnot : ¬ (A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j →
        m ≠ ∑ i ∈ Finset.Icc a b, A i) := by
      intro hmem
      have := (hA.2.2 j).2 hmem
      omega
    push Not at hnot
    obtain ⟨a, b, _, hab⟩ := hnot h
    refine ⟨a, b, ?_, hab.symm⟩
    by_contra hba
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hab
    omega

end A7E359

open A7E359 in
theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R1.H1 := by
  intro A hA B hB
  classical
  have hmono : Monotone A := hA.2.1.monotone
  have hgrow : ∀ i, i + 1 ≤ A i := grow A hA
  have hX0 : 0 < 16 * B ^ 2 := by positivity
  set X := 16 * B ^ 2 with hX
  let sm : ℕ × ℕ → ℕ := fun ab => ∑ i ∈ Finset.Icc ab.1 ab.2, A i
  let S := ((Finset.range X) ×ˢ (Finset.range X)).filter
    (fun ab => ab.1 ≤ ab.2 ∧ sm ab ≤ X)
  have hlow : ∀ a b c, a ≤ c → c ≤ b → (b + 1 - c) * A c ≤ ∑ i ∈ Finset.Icc a b, A i := by
    intro a b c hac hcb
    calc (b + 1 - c) * A c = ∑ i ∈ Finset.Icc c b, A c := by
          simp [Nat.card_Icc]
      _ ≤ ∑ i ∈ Finset.Icc c b, A i :=
          Finset.sum_le_sum (fun i hi => hmono (Finset.mem_Icc.mp hi).1)
      _ ≤ ∑ i ∈ Finset.Icc a b, A i :=
          Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc hac le_rfl)
  have hcover : Finset.Icc 1 X ⊆ S.image sm := by
    intro m hm
    obtain ⟨hm1, hmX⟩ := Finset.mem_Icc.mp hm
    obtain ⟨a, b, hab, hsum⟩ := block A hA m hm1
    have hAb : A b ≤ ∑ i ∈ Finset.Icc a b, A i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (A i)) (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    have hb : b < X := by
      have := hgrow b
      omega
    refine Finset.mem_image.mpr ⟨(a, b), ?_, hsum⟩
    simp only [S, sm, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, hb⟩, hab, by omega⟩
  have hXS : X ≤ S.card := by
    have h1 := Finset.card_le_card hcover
    rw [Nat.card_Icc] at h1
    have h2 := Finset.card_image_le (s := S) (f := sm)
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun ab => ab.1 < B)
  have hlowcard : (S.filter (fun ab => ab.1 < B)).card ≤ 8 * B ^ 2 := by
    have hsub : S.filter (fun ab => ab.1 < B) ⊆ (Finset.range B) ×ˢ (Finset.range (8 * B)) := by
      intro ab hab
      simp only [S, sm, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
      obtain ⟨⟨⟨_, _⟩, hle, hsx⟩, haB⟩ := hab
      refine ⟨haB, ?_⟩
      by_contra hb
      push Not at hb
      have h1 := hlow ab.1 ab.2 (4 * B) (by omega) (by omega)
      have h2 := hgrow (4 * B)
      have h3 : (4 * B + 1) * (4 * B + 1) ≤ (ab.2 + 1 - 4 * B) * A (4 * B) :=
        Nat.mul_le_mul (by omega) h2
      have h4 : (4 * B + 1) * (4 * B + 1) ≤ 16 * B ^ 2 := h3.trans (h1.trans hsx)
      nlinarith
    calc _ ≤ ((Finset.range B) ×ˢ (Finset.range (8 * B))).card := Finset.card_le_card hsub
      _ = 8 * B ^ 2 := by simp [Finset.card_product]; ring
  have hhighcard : (S.filter (fun ab => ¬ ab.1 < B)).card ≤
      ∑ a ∈ Finset.Ico B X, X / A a := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.Ico B X)]
    · apply Finset.sum_le_sum
      intro a ha
      calc _ ≤ (Finset.Ico a (a + X / A a)).card := by
            apply Finset.card_le_card_of_injOn Prod.snd
            · intro ab hab
              simp only [S, sm, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
                Finset.mem_range, Set.mem_ofPred_eq] at hab
              obtain ⟨⟨⟨⟨_, _⟩, hle, hsx⟩, _⟩, hfst⟩ := hab
              have hApos : 0 < A a := by have := hgrow a; omega
              have h1 := hlow ab.1 ab.2 ab.1 le_rfl hle
              rw [hfst] at h1 hle hsx
              have h2 : ab.2 + 1 - a ≤ X / A a :=
                (Nat.le_div_iff_mul_le hApos).mpr (h1.trans hsx)
              simp only [Finset.coe_Ico, Set.mem_Ico]
              omega
            · intro x hx y hy hxy
              simp only [S, sm, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
                Finset.mem_range, Set.mem_ofPred_eq] at hx hy
              exact Prod.ext (hx.2.trans hy.2.symm) hxy
        _ = X / A a := by simp
    · intro ab hab
      simp only [S, sm, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Set.mem_ofPred_eq] at hab
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
  have hnat : X ≤ 8 * B ^ 2 + ∑ a ∈ Finset.Ico B X, X / A a := by omega
  have hApos : ∀ i, (0 : ℝ) < A i := fun i => by
    have := hgrow i
    exact_mod_cast (by omega : 0 < A i)
  have hreal : (X : ℝ) ≤ 8 * (B : ℝ) ^ 2 + (X : ℝ) * ∑ a ∈ Finset.Ico B X, (1 : ℝ) / A a := by
    have h1 : ((X : ℕ) : ℝ) ≤ ((8 * B ^ 2 + ∑ a ∈ Finset.Ico B X, X / A a : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sum] at h1
    have h2 : ∑ a ∈ Finset.Ico B X, ((X / A a : ℕ) : ℝ) ≤
        ∑ a ∈ Finset.Ico B X, (X : ℝ) * (1 / A a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [mul_one_div]
      exact Nat.cast_div_le
    rw [Finset.mul_sum]
    push_cast at h1
    linarith
  have hsub : ∑ a ∈ Finset.Ico B X, (1 : ℝ) / A a ≤
      ∑ i ∈ Finset.Ico B (X + 1), (1 : ℝ) / A i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
    intro i _ _
    exact (one_div_pos.mpr (hApos i)).le
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX0
  have hXr : (X : ℝ) = 16 * (B : ℝ) ^ 2 := by rw [hX]; push_cast; ring
  by_contra hcon
  push Not at hcon
  have hlt : (X : ℝ) * ∑ a ∈ Finset.Ico B X, (1 : ℝ) / A a < (X : ℝ) * (1 / 2) :=
    mul_lt_mul_of_pos_left (lt_of_le_of_lt hsub hcon) hXpos
  rw [hXr] at hlt hreal
  have hB2 : (0 : ℝ) < (B : ℝ) ^ 2 := by
    have : (0 : ℝ) < B := by exact_mod_cast hB
    positivity
  linarith
