import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1

open Filter
open HardyLittlewood

namespace A8HL

lemma numRes_comp {k : ℕ} (m : Fin k.succ → ℕ) (σ : Equiv.Perm (Fin k.succ)) (q : ℕ) :
    Nat.numResidues q (m ∘ σ) = Nat.numResidues q m := by
  unfold Nat.numResidues
  congr 1
  exact σ.surjective.range_comp (fun i => (m i : ZMod q))

lemma ptc_comp {k : ℕ} (m : Fin k.succ → ℕ) (σ : Equiv.Perm (Fin k.succ)) (hσ : σ 0 = 0)
    (n : ℕ) : Nat.primeTupleCounting (m ∘ σ) n = Nat.primeTupleCounting m n := by
  have hP : IsAdmissiblePrimeConstellation (m ∘ σ) = IsAdmissiblePrimeConstellation m := by
    funext p
    apply propext
    unfold IsAdmissiblePrimeConstellation IsPrimeConstellation
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simpa [hσ] using h0
      · intro i hi
        have := h1 (σ.symm i) (by
          intro h; apply hi; rw [← σ.apply_symm_apply i, h, hσ])
        simpa using this
      · intro i
        simpa using h2 (σ.symm i)
      · intro q hq hs
        exact h3 q hq (hs.comp σ.surjective)
    · rintro ⟨⟨h0, h1, h2⟩, h3⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simpa [hσ] using h0
      · intro i hi
        exact h1 (σ i) (by intro h; apply hi; rw [← hσ] at h; exact σ.injective h)
      · intro i
        exact h2 (σ i)
      · intro q hq hs
        apply h3 q hq
        have := hs.comp σ.symm.surjective
        simpa [Function.comp_def] using this
  unfold Nat.primeTupleCounting
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [Finset.mem_filter, hP]

theorem sol : (∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → StrictMono m → (∀ i ≠ 0, Even (m i)) →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m < q) →
    ∀ j : ℕ, ∃ S : Finset {q : ℕ // q.Prime ∧ 3 ≤ q},
      ∀ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q}, S ⊆ s →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          |(Nat.primeTupleCounting m n : ℝ) /
            (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ) -
           2 ^ k * ∏ q ∈ s,
            (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ| ≤
          1 / ((j : ℝ) + 1)) →
  (∀ {k : ℕ} (m : Fin k.succ → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    ∀ᶠ n : ℕ in atTop, dist ((Nat.primeTupleCounting m n : ℝ) /
      (∫ t in (2 : ℝ)..n, 1 / t.log ^ k.succ))
      (2 ^ k * ∏ q ∈ s,
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ) < ε) := by
  intro hH k m hm0 hev hinj hns ε hε
  set σ := Tuple.sort m with hσdef
  have hmono : Monotone (m ∘ σ) := Tuple.monotone_sort m
  have hinj' : Function.Injective (m ∘ σ) := hinj.comp σ.injective
  have hsm : StrictMono (m ∘ σ) := hmono.strictMono_of_injective hinj'
  have hσ0 : σ 0 = 0 := by
    have h1 : (m ∘ σ) 0 ≤ (m ∘ σ) (σ.symm 0) := hmono (Fin.zero_le _)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hm0] at h1
    have : m (σ 0) = m 0 := by rw [hm0]; omega
    exact hinj this
  have hm0' : (m ∘ σ) 0 = 0 := by simp [hσ0, hm0]
  have hev' : ∀ i ≠ 0, Even ((m ∘ σ) i) := by
    intro i hi
    apply hev
    intro h; apply hi; rw [← hσ0] at h; exact σ.injective h
  have hres : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q (m ∘ σ) < q := by
    intro q
    rw [numRes_comp]
    have : NeZero (q : ℕ) := ⟨by have := q.2.1.pos; omega⟩
    unfold Nat.numResidues
    have hlt : Set.range (fun i => (m i : ZMod q)) ⊂ Set.univ := by
      rw [Set.ssubset_univ_iff]
      intro h
      exact hns q (Set.range_eq_univ.mp h)
    have := Set.ncard_lt_ncard hlt (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_zmod] at this
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨S, hS⟩ := hH (m ∘ σ) hm0' hsm hev' hres j
  rw [Filter.eventually_atTop]
  refine ⟨S, fun s hs => ?_⟩
  obtain ⟨N, hN⟩ := hS s hs
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [ptc_comp m σ hσ0 n] at h
  simp only [numRes_comp] at h
  rw [Real.dist_eq]
  linarith

end A8HL

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  exact A8HL.sol
