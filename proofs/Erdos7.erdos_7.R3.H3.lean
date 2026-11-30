import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

namespace A8E7R3H3

theorem fiber (p : ℕ) (F : Finset (ℕ × ℤ)) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcov : ∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2)
    (hmod : ∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1)
    (hcard : (F.filter fun c => c.1 = p).card = 2)
    (huniq : ∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)
    (h0 : (p, (0 : ℤ)) ∈ F) (h1 : (p, (1 : ℤ)) ∈ F) :
    ∃ B : Finset (ℕ × ℤ), ∃ L : Fin p → Finset (ℕ × ℤ),
      p.Prime ∧ 3 ≤ p ∧
        (∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1) ∧
        (∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,
          (∃ c ∈ B, (c.1 : ℤ) ∣ z - c.2) ∨
            ∃ c ∈ L ξ, (c.1 : ℤ) ∣ z - c.2) ∧
        (∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d) ∧
        (∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d) := by
  have hp0 : 0 < p := hp.pos
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp0
  -- the two classes modulo p
  have hpair : F.filter (fun c => c.1 = p) = {(p, 0), (p, 1)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h0, rfl⟩
      · exact Finset.mem_filter.mpr ⟨h1, rfl⟩
    · rw [hcard, Finset.card_pair]
      simp
  -- the p-free part of the product of the moduli
  set Q : ℕ := ∏ c ∈ F, c.1 with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ, Finset.prod_ne_zero_iff]
    intro c hc
    have := (hmod c hc).1
    omega
  set N : ℕ := Q / p ^ Q.factorization p with hN
  have hcoN : Nat.Coprime p N := Nat.coprime_ordCompl hp hQ0
  have hdivN : ∀ d : ℕ, d ∣ Q → ¬ p ∣ d → (d : ℤ) ∣ (N : ℤ) := by
    intro d hd hpd
    exact_mod_cast Nat.dvd_ordCompl_of_dvd_not_dvd hd hpd
  -- quotient of a lifted modulus
  have hlift : ∀ c ∈ F, p ∣ c.1 → c.1 ≠ p →
      1 < c.1 / p ∧ Odd (c.1 / p) ∧ ¬ p ∣ c.1 / p ∧ c.1 = p * (c.1 / p) := by
    intro c hc hpc hne
    obtain ⟨hgt, hodd, hsq⟩ := hmod c hc
    obtain ⟨k, hk⟩ := hpc
    have hkp : c.1 / p = k := by rw [hk]; exact Nat.mul_div_cancel_left k hp0
    rw [hkp]
    refine ⟨?_, ?_, ?_, hk⟩
    · rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k
        · omega
        · exact absurd (by rw [hk, mul_one]) hne
      · omega
    · rw [hk] at hodd
      exact (Nat.odd_mul.mp hodd).2
    · intro hpk
      obtain ⟨j, hj⟩ := hpk
      have : p * p ∣ c.1 := ⟨j, by rw [hk, hj]; ring⟩
      have hu := hsq p this
      rw [Nat.isUnit_iff] at hu
      exact hp.one_lt.ne' hu
  refine ⟨F.filter (fun c => ¬ p ∣ c.1),
    fun ξ => (F.filter (fun c => p ∣ c.1 ∧ c.1 ≠ p ∧ c.2 % (p : ℤ) = (ξ.val : ℤ))).image
      (fun c => (c.1 / p, c.2)), hp, hp3, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact ⟨(hmod c hc.1).1, (hmod c hc.1).2.1, hc.2⟩
  · intro ξ c hc
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_filter] at hc0
    obtain ⟨a1, a2, a3, -⟩ := hlift c0 hc0.1 hc0.2.1 hc0.2.2.1
    exact ⟨a1, a2, a3⟩
  · intro ξ hξ z
    -- choose y with y ≡ ξ (mod p) and y ≡ z (mod N)
    set z' : ℕ := (z % (N : ℤ)).toNat with hz'
    have hNpos : 0 < N := Nat.pos_of_ne_zero (by
      intro h
      rw [h] at hcoN
      simp at hcoN
      exact hp.one_lt.ne' hcoN)
    have hz'c : ((z' : ℕ) : ℤ) = z % (N : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hNpos.ne'))
    set y : ℕ := (Nat.chineseRemainder hcoN ξ.val z').1 with hy
    have hy1 : y ≡ ξ.val [MOD p] := (Nat.chineseRemainder hcoN ξ.val z').2.1
    have hy2 : y ≡ z' [MOD N] := (Nat.chineseRemainder hcoN ξ.val z').2.2
    have hyp : (p : ℤ) ∣ (y : ℤ) - ξ.val := by
      have := Nat.modEq_iff_dvd.mp hy1.symm
      exact this
    have hyN : (N : ℤ) ∣ (y : ℤ) - z := by
      have h1 : (N : ℤ) ∣ (y : ℤ) - z' := Nat.modEq_iff_dvd.mp hy2.symm
      have h2 : (N : ℤ) ∣ (z' : ℤ) - z := by
        rw [hz'c]
        have := Int.emod_emod_of_dvd z (dvd_refl (N : ℤ))
        exact (Int.ModEq.dvd (Int.mod_modEq z N).symm)
      have : (y : ℤ) - z = ((y : ℤ) - z') + ((z' : ℤ) - z) := by ring
      rw [this]
      exact dvd_add h1 h2
    obtain ⟨c, hc, hdvd⟩ := hcov y
    have hcQ : c.1 ∣ Q := Finset.dvd_prod_of_mem _ hc
    by_cases hpc : p ∣ c.1
    · by_cases hcp : c.1 = p
      · exfalso
        have hcm : c ∈ F.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hc, hcp⟩
        rw [hpair] at hcm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
        have hξlt : ξ.val < p := ξ.isLt
        rcases hcm with rfl | rfl
        · have h3 : (p : ℤ) ∣ (ξ.val : ℤ) := by
            have := dvd_sub hdvd hyp
            simp only at this
            have e : (y : ℤ) - 0 - ((y : ℤ) - ξ.val) = ξ.val := by ring
            rw [e] at this
            exact this
          have h4 : p ∣ ξ.val := by exact_mod_cast h3
          have := Nat.le_of_dvd (by omega) h4
          omega
        · have h3 : (p : ℤ) ∣ (ξ.val : ℤ) - 1 := by
            have := dvd_sub hdvd hyp
            have e : (y : ℤ) - 1 - ((y : ℤ) - ξ.val) = (ξ.val : ℤ) - 1 := by ring
            rw [e] at this
            exact this
          have h4 : p ∣ ξ.val - 1 := by
            have e : ((ξ.val - 1 : ℕ) : ℤ) = (ξ.val : ℤ) - 1 := by push_cast [show 1 ≤ ξ.val by omega]; ring
            rw [← e] at h3
            exact_mod_cast h3
          have := Nat.le_of_dvd (by omega) h4
          omega
      · right
        obtain ⟨a1, a2, a3, a4⟩ := hlift c hc hpc hcp
        refine ⟨(c.1 / p, c.2), Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr
          ⟨hc, hpc, hcp, ?_⟩, rfl⟩, ?_⟩
        · have hpc' : (p : ℤ) ∣ (c.1 : ℤ) := by exact_mod_cast hpc
          have h3 : (p : ℤ) ∣ c.2 - ξ.val := by
            have := dvd_sub (dvd_trans hpc' hdvd) hyp
            have e : (y : ℤ) - c.2 - ((y : ℤ) - ξ.val) = -(c.2 - ξ.val) := by ring
            rw [e, dvd_neg] at this
            exact this
          have hm : c.2 ≡ (ξ.val : ℤ) [ZMOD (p : ℤ)] := (Int.modEq_iff_dvd.mpr
            (by rw [← neg_sub, dvd_neg]; exact h3))
          rw [hm]
          exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ξ.isLt)
        · have hk : ((c.1 / p : ℕ) : ℤ) ∣ (c.1 : ℤ) := by
            exact_mod_cast Nat.div_dvd_of_dvd hpc
          have hkN : ((c.1 / p : ℕ) : ℤ) ∣ (N : ℤ) :=
            hdivN _ (dvd_trans (Nat.div_dvd_of_dvd hpc) hcQ) a3
          have e : z - c.2 = ((y : ℤ) - c.2) - ((y : ℤ) - z) := by ring
          show ((c.1 / p : ℕ) : ℤ) ∣ z - c.2
          rw [e]
          exact dvd_sub (dvd_trans hk hdvd) (dvd_trans hkN hyN)
    · left
      refine ⟨c, Finset.mem_filter.mpr ⟨hc, hpc⟩, ?_⟩
      have hcN := hdivN c.1 hcQ hpc
      have e : z - c.2 = ((y : ℤ) - c.2) - ((y : ℤ) - z) := by ring
      rw [e]
      exact dvd_sub hdvd (dvd_trans hcN hyN)
  · intro c hc d hd hcd
    rw [Finset.mem_filter] at hc hd
    exact huniq c hc.1 d hd.1 hcd (fun h => hc.2 (h ▸ dvd_refl p))
  · intro ξ η c hc d hd hcd
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter] at hc0 hd0
    obtain ⟨-, -, -, ec⟩ := hlift c0 hc0.1 hc0.2.1 hc0.2.2.1
    obtain ⟨-, -, -, ed⟩ := hlift d0 hd0.1 hd0.2.1 hd0.2.2.1
    have h1eq : c0.1 = d0.1 := by
      have : c0.1 / p = d0.1 / p := hcd
      rw [ec, ed, this]
    have := huniq c0 hc0.1 d0 hd0.1 h1eq hc0.2.2.1
    subst this
    refine ⟨?_, rfl⟩
    apply Fin.ext
    have e1 := hc0.2.2.2
    have e2 := hd0.2.2.2
    rw [e1] at e2
    exact_mod_cast e2

end A8E7R3H3

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H3 := by
  unfold OMA.R_Erdos7_erdos_7_R3.H3
  intro IsDC IsNDC FD p F hF
  obtain ⟨⟨hp, hp3, hcov, hmod, hcard, -, huniq⟩, h0, h1⟩ := hF
  exact A8E7R3H3.fiber p F hp hp3 hcov hmod hcard huniq h0 h1
