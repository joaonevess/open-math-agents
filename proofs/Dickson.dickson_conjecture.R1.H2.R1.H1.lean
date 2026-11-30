import OMAReductions.R_Dickson_dickson_conjecture_R1_H2_R1

open Polynomial

namespace A8Dickson

lemma lin {f : ℤ[X]} (hd : f.degree = 1) : f = C (f.coeff 1) * X + C (f.coeff 0) :=
  eq_X_add_C_of_degree_le_one hd.le

lemma coeff1_pos {f : ℤ[X]} (hd : f.degree = 1) (hb : BunyakovskyCondition f) : 0 < f.coeff 1 := by
  have hn : f.natDegree = 1 := natDegree_eq_of_degree_eq_some hd
  have := hb.2.2
  rwa [leadingCoeff, hn] at this

lemma eval_lin {f : ℤ[X]} (hd : f.degree = 1) (n : ℤ) : f.eval n = f.coeff 1 * n + f.coeff 0 := by
  conv_lhs => rw [lin hd]
  simp

lemma toNat_coeff1 {f : ℤ[X]} (hd : f.degree = 1) (hb : BunyakovskyCondition f) :
    (((f.coeff 1).toNat : ℕ) : ℤ) = f.coeff 1 :=
  Int.toNat_of_nonneg (coeff1_pos hd hb).le

lemma coprime_of_irr {f : ℤ[X]} (hd : f.degree = 1) (hb : BunyakovskyCondition f) :
    Nat.Coprime (f.coeff 1).toNat (f.coeff 0).natAbs := by
  have ha : 0 < f.coeff 1 := coeff1_pos hd hb
  set d := Nat.gcd (f.coeff 1).toNat (f.coeff 0).natAbs with hdd
  have hda : (d : ℤ) ∣ f.coeff 1 := by
    have h1 : d ∣ (f.coeff 1).toNat := Nat.gcd_dvd_left _ _
    rw [← toNat_coeff1 hd hb]
    exact Int.natCast_dvd_natCast.mpr h1
  have hdb : (d : ℤ) ∣ f.coeff 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨a', ha'⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  have hf : f = C (d : ℤ) * (C a' * X + C b') := by
    conv_lhs => rw [lin hd]
    rw [ha', hb', C_mul, C_mul]
    ring
  rcases hb.2.1.isUnit_or_isUnit hf with hu | hu
  · have h2 := Polynomial.isUnit_C.mp hu
    rcases Int.isUnit_iff.mp h2 with h1 | h1
    · show d = 1
      exact_mod_cast h1
    · have := Int.natCast_nonneg d
      omega
  · exfalso
    have hdeg := degree_eq_zero_of_isUnit hu
    have ha'0 : a' ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ha'
      omega
    rw [degree_linear ha'0] at hdeg
    exact absurd hdeg (by decide)

theorem sol : (∀ S : Finset (ℕ × ℤ),
    (∀ ab ∈ S, 0 < ab.1 ∧ Nat.Coprime ab.1 ab.2.natAbs) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ ab ∈ S, ¬ (p : ℤ) ∣ (ab.1 : ℤ) * (r : ℤ) + ab.2) →
    2 ≤ S.card →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ ab ∈ S, ∃ q : ℕ, q.Prime ∧ (ab.1 : ℤ) * (n : ℤ) + ab.2 = (q : ℤ)) →
  (∀ fs : Finset ℤ[X], (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) → SchinzelCondition fs →
    2 ≤ fs.card → Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}) := by
  intro hS fs hfs hsch hcard
  set S : Finset (ℕ × ℤ) := fs.image (fun f => ((f.coeff 1).toNat, f.coeff 0)) with hSdef
  have hinj : Set.InjOn (fun f : ℤ[X] => ((f.coeff 1).toNat, f.coeff 0)) fs := by
    intro f hf g hg hfg
    simp only [Prod.mk.injEq] at hfg
    have h1 : f.coeff 1 = g.coeff 1 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) hfg.1
      simp only [toNat_coeff1 (hfs f hf).1 (hfs f hf).2, toNat_coeff1 (hfs g hg).1 (hfs g hg).2] at this
      exact this
    rw [lin (hfs f hf).1, lin (hfs g hg).1, h1, hfg.2]
  have hScard : 2 ≤ S.card := by rw [Finset.card_image_of_injOn hinj]; exact hcard
  have hS1 : ∀ ab ∈ S, 0 < ab.1 ∧ Nat.Coprime ab.1 ab.2.natAbs := by
    intro ab hab
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hab
    exact ⟨Int.lt_toNat.mpr (coeff1_pos (hfs f hf).1 (hfs f hf).2),
      coprime_of_irr (hfs f hf).1 (hfs f hf).2⟩
  have hS2 : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧
      ∀ ab ∈ S, ¬ (p : ℤ) ∣ (ab.1 : ℤ) * (r : ℤ) + ab.2 := by
    intro p hp
    obtain ⟨n, hn⟩ := hsch p hp
    refine ⟨n % p, Nat.mod_lt _ hp.pos, ?_⟩
    intro ab hab hdvd
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hab
    apply hn f hf
    rw [eval_lin (hfs f hf).1]
    simp only [toNat_coeff1 (hfs f hf).1 (hfs f hf).2] at hdvd
    have hn' : (n : ℤ) = p * ((n / p : ℕ) : ℤ) + ((n % p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    rw [hn']
    have e : f.coeff 1 * (↑p * ↑(n / p) + ↑(n % p)) + f.coeff 0 =
        (f.coeff 1 * ↑(n % p) + f.coeff 0) + p * (f.coeff 1 * ((n / p : ℕ) : ℤ)) := by ring
    rw [e]
    exact dvd_add hdvd (dvd_mul_right _ _)
  have key := hS S hS1 hS2 hScard
  have hinf : {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hNn, hn⟩ := key (N + 1)
    refine ⟨n, ?_, by omega⟩
    intro f hf
    obtain ⟨q, hq, hqe⟩ := hn _ (Finset.mem_image_of_mem _ hf)
    rw [eval_lin (hfs f hf).1]
    simp only [toNat_coeff1 (hfs f hf).1 (hfs f hf).2] at hqe
    rw [hqe, Int.natAbs_natCast]
    exact hq
  exact hinf.to_subtype

end A8Dickson

theorem OMA.solution : OMA.R_Dickson_dickson_conjecture_R1_H2_R1.H1 := by
  exact A8Dickson.sol
