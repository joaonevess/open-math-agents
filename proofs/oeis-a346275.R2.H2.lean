import OMAReductions.R_oeis_a346275_R2

namespace A9A346275

open Finset

lemma covers (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) (hx : orderOf x = p - 1) (c : ZMod p)
    (hc : c ≠ 0) : ∃ i < p - 1, x ^ i = c := by
  have hpos : 0 < p - 1 := by have := hp.out.two_le; omega
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h1 := pow_orderOf_eq_one (0 : ZMod p)
    rw [hx, zero_pow hpos.ne'] at h1
    exact zero_ne_one h1
  have hinj : Set.InjOn (fun i => x ^ i) (Set.Iio (p - 1)) := by
    rw [← hx]; exact pow_injOn_Iio_orderOf
  have hS : ((range (p - 1)).image (fun i => x ^ i)).card = p - 1 := by
    rw [card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      exact hinj (by simpa using ha) (by simpa using hb) hab
  have hsub : (range (p - 1)).image (fun i => x ^ i) ⊆ univ.erase 0 := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    simp [pow_ne_zero i hx0]
  have hcard : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have heq : (range (p - 1)).image (fun i => x ^ i) = univ.erase 0 :=
    eq_of_subset_of_card_le hsub (by rw [hcard, hS])
  have hmem : c ∈ (range (p - 1)).image (fun i => x ^ i) := by rw [heq]; simp [hc]
  obtain ⟨i, hi, hic⟩ := mem_image.mp hmem
  exact ⟨i, mem_range.mp hi, hic⟩

end A9A346275

theorem OMA.solution : OMA.R_oeis_a346275_R2.H2 := by
  intro p n hp ho hpn hd
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hd (by simp)
  have h9 : 9 * ((10 ^ n - 1) / 9) = 10 ^ n - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow 10 1 n
    simp only [one_pow] at h
    exact Nat.mul_div_cancel' h
  have h1 : 1 ≤ 10 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hRz : (9 : ZMod p) * (((10 ^ n - 1) / 9 : ℕ) : ZMod p) = (10 : ZMod p) ^ n - 1 := by
    have h := congrArg (fun m : ℕ => (m : ZMod p)) h9
    simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  have hxn : (10 : ZMod p) ^ n ≠ 1 := by
    intro h
    exact hd (ho ▸ orderOf_dvd_of_pow_eq_one h)
  have hRne : (((10 ^ n - 1) / 9 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hRz
    exact hxn (sub_eq_zero.mp hRz.symm)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  obtain ⟨i, hi, hxi⟩ := A9A346275.covers p 10 ho
    (-(((10 ^ n - 1) / 9 : ℕ) : ZMod p) / 2) (by
      intro h
      rw [div_eq_zero_iff, neg_eq_zero] at h
      tauto)
  refine ⟨i, by omega, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hxi]
  calc (((10 ^ n - 1) / 9 : ℕ) : ZMod p) + 2 * (-(((10 ^ n - 1) / 9 : ℕ) : ZMod p) / 2)
      = (((10 ^ n - 1) / 9 : ℕ) : ZMod p) - (((10 ^ n - 1) / 9 : ℕ) : ZMod p) * (2 / 2) := by
        ring
    _ = 0 := by rw [div_self h2ne]; ring
