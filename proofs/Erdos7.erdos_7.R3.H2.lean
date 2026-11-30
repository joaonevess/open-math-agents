import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

namespace A8E7R3

theorem norm (p : ℕ) (F : Finset (ℕ × ℤ)) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcov : ∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2)
    (hmod : ∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1)
    (hcard : (F.filter fun c => c.1 = p).card = 2)
    (hdist : ∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2)
    (huniq : ∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d) :
    ∃ F' : Finset (ℕ × ℤ),
      (p.Prime ∧ 3 ≤ p ∧
        (∀ z : ℤ, ∃ c ∈ F', (c.1 : ℤ) ∣ z - c.2) ∧
        (∀ c ∈ F', 1 < c.1 ∧ Odd c.1 ∧ Squarefree c.1) ∧
        ((F'.filter fun c => c.1 = p).card = 2) ∧
        (∀ c ∈ F', ∀ d ∈ F', c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
        (∀ c ∈ F', ∀ d ∈ F', c.1 = d.1 → c.1 ≠ p → c = d)) ∧
      (p, (0 : ℤ)) ∈ F' ∧ (p, (1 : ℤ)) ∈ F' := by
  obtain ⟨x, y, hxy, hfil⟩ := Finset.card_eq_two.mp hcard
  have hxm : x ∈ F.filter (fun c => c.1 = p) := by rw [hfil]; simp
  have hym : y ∈ F.filter (fun c => c.1 = p) := by rw [hfil]; simp
  rw [Finset.mem_filter] at hxm hym
  obtain ⟨hxF, hx1⟩ := hxm
  obtain ⟨hyF, hy1⟩ := hym
  have hba : ¬ (p : ℤ) ∣ y.2 - x.2 := hdist y hyF x hxF hy1 hx1 (Ne.symm hxy)
  -- inverse of (b - a) modulo p
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (p : ℤ) (y.2 - x.2) :=
    (Irreducible.coprime_iff_not_dvd hpi.irreducible).mpr hba
  obtain ⟨s, v, hsv⟩ := hcop
  -- s * p + v * (b - a) = 1
  set v' : ℕ := (v % (p : ℤ)).toNat with hv'
  have hv'c : ((v' : ℕ) : ℤ) = v % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
  have hpv : (p : ℤ) ∣ (v' : ℤ) * (y.2 - x.2) - 1 := by
    rw [hv'c]
    have : (v % (p : ℤ)) * (y.2 - x.2) - 1 =
        -(s * p) + (v % (p : ℤ) - v) * (y.2 - x.2) + (s * p + v * (y.2 - x.2) - 1) := by ring
    rw [this, hsv, sub_self, add_zero]
    apply dvd_add
    · exact dvd_neg.mpr (dvd_mul_left _ _)
    · apply dvd_mul_of_dvd_left
      have := Int.emod_emod_of_dvd v (dvd_refl (p : ℤ))
      exact (Int.ModEq.dvd (Int.mod_modEq v p).symm)
  -- the modulus product
  set L : ℕ := ∏ c ∈ F, c.1 with hL
  have hL0 : L ≠ 0 := by
    rw [hL, Finset.prod_ne_zero_iff]
    intro c hc
    have := (hmod c hc).1
    omega
  have hcoN : Nat.Coprime p (L / p ^ L.factorization p) := Nat.coprime_ordCompl hp hL0
  set w : ℕ := (Nat.chineseRemainder hcoN v' 1).1 with hw
  have hw1 : w ≡ v' [MOD p] := (Nat.chineseRemainder hcoN v' 1).2.1
  have hw2 : w ≡ 1 [MOD (L / p ^ L.factorization p)] := (Nat.chineseRemainder hcoN v' 1).2.2
  have hwv : (p : ℤ) ∣ (v' : ℤ) - w := Nat.modEq_iff_dvd.mp hw1
  have hwb : (p : ℤ) ∣ (w : ℤ) * (y.2 - x.2) - 1 := by
    have : (w : ℤ) * (y.2 - x.2) - 1 =
        ((v' : ℤ) * (y.2 - x.2) - 1) - ((v' : ℤ) - w) * (y.2 - x.2) := by ring
    rw [this]
    exact dvd_sub hpv (dvd_mul_of_dvd_left hwv _)
  have hcopw : Nat.Coprime w L := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self L p]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdw
      have h1 : (p : ℤ) ∣ (w : ℤ) := by exact_mod_cast hdw
      have h2 : (p : ℤ) ∣ (w : ℤ) * (y.2 - x.2) := dvd_mul_of_dvd_left h1 _
      have h3 : (p : ℤ) ∣ 1 := by
        have := dvd_sub h2 hwb
        simpa using this
      have h4 : p ∣ 1 := by exact_mod_cast h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
    · have := Nat.ModEq.gcd_eq hw2
      rw [Nat.gcd_one_left] at this
      exact this
  obtain ⟨A, B, hAB⟩ := Nat.isCoprime_iff_coprime.mpr hcopw
  -- A * w + B * L = 1
  let f : ℕ × ℤ → ℕ × ℤ := fun c => (c.1, ((w : ℤ) * (c.2 - x.2)) % (c.1 : ℤ))
  have hf1 : ∀ c, (f c).1 = c.1 := fun c => rfl
  have hfx : f x = (p, 0) := by
    simp only [f, hx1, sub_self, mul_zero, Int.zero_emod]
  have hfy : f y = (p, 1) := by
    simp only [f, hy1]
    congr 1
    have hmod1 : (w : ℤ) * (y.2 - x.2) ≡ 1 [ZMOD (p : ℤ)] :=
      (Int.modEq_iff_dvd.mpr (by rw [← neg_sub]; exact dvd_neg.mpr hwb))
    rw [hmod1]
    exact Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (show 1 < p by omega))
  refine ⟨F.image f, ⟨hp, hp3, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    obtain ⟨c, hc, hdvd⟩ := hcov (A * z + x.2)
    refine ⟨f c, Finset.mem_image_of_mem f hc, ?_⟩
    have hcL : (c.1 : ℤ) ∣ (L : ℤ) := by exact_mod_cast Finset.dvd_prod_of_mem _ hc
    have h1 : (c.1 : ℤ) ∣ A * w - 1 := by
      have : A * (w : ℤ) - 1 = -(B * L) := by linarith
      rw [this]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hcL _)
    show (c.1 : ℤ) ∣ z - ((w : ℤ) * (c.2 - x.2)) % (c.1 : ℤ)
    rw [Int.emod_def]
    have e : z - ((w : ℤ) * (c.2 - x.2) - (c.1 : ℤ) * ((w : ℤ) * (c.2 - x.2) / (c.1 : ℤ))) =
        (w : ℤ) * (A * z + x.2 - c.2) - (A * w - 1) * z +
          (c.1 : ℤ) * ((w : ℤ) * (c.2 - x.2) / (c.1 : ℤ)) := by ring
    rw [e]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_of_dvd_left h1 _))
      (dvd_mul_right _ _)
  · intro c hc
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hc
    exact hmod c0 hc0
  · have : (F.image f).filter (fun c => c.1 = p) = {(p, 0), (p, 1)} := by
      rw [Finset.filter_image]
      have hfilt : F.filter (fun a => (f a).1 = p) = F.filter (fun c => c.1 = p) := rfl
      rw [hfilt, hfil, Finset.image_insert, Finset.image_singleton, hfx, hfy]
    rw [this, Finset.card_pair]
    simp
  · intro c hc d hd hc1 hd1 hcd
    have hcm : c ∈ (F.image f).filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hc, hc1⟩
    have hdm : d ∈ (F.image f).filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hd, hd1⟩
    rw [Finset.filter_image] at hcm hdm
    have hfilt : F.filter (fun a => (f a).1 = p) = F.filter (fun c => c.1 = p) := rfl
    rw [hfilt, hfil, Finset.image_insert, Finset.image_singleton, hfx, hfy] at hcm hdm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcm hdm
    have hp1 : ¬ (p : ℤ) ∣ 1 := by
      intro h
      have h4 : p ∣ 1 := by exact_mod_cast h
      exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
    rcases hcm with rfl | rfl <;> rcases hdm with rfl | rfl
    · exact absurd rfl hcd
    · simpa using hp1
    · simpa using hp1
    · exact absurd rfl hcd
  · intro c hc d hd hcd hcp
    obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d0, hd0, rfl⟩ := Finset.mem_image.mp hd
    rw [huniq c0 hc0 d0 hd0 hcd hcp]
  · rw [← hfx]; exact Finset.mem_image_of_mem f hxF
  · rw [← hfy]; exact Finset.mem_image_of_mem f hyF

end A8E7R3

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H2 := by
  unfold OMA.R_Erdos7_erdos_7_R3.H2
  intro IsDC p F hF
  obtain ⟨hp, hp3, hcov, hmod, hcard, hdist, huniq⟩ := hF
  exact A8E7R3.norm p F hp hp3 hcov hmod hcard hdist huniq
