import OMAReductions.R_Erdos1052_erdos_1052_R38

namespace A5E1052R38

open Finset

lemma fpos {n p : ℕ} (hn : 0 < n) (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hp)

lemma term1 (p a : ℕ) (ha : 1 ≤ a) : (p ^ a + p ^ (a - 1)) * p = p ^ a * (p + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

lemma term2 (p a : ℕ) (ha : 1 ≤ a) : p * (1 + p ^ a) ≤ (p + 1) * p ^ a := by
  have : p ≤ p ^ a := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp ha
  nlinarith

lemma part1 (n : ℕ) (hn : 0 < n) (hpn : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) :
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) *
      (∏ p ∈ n.primeFactors, p) = n * (∏ p ∈ n.primeFactors, (p + 1)) := by
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun p hp => term1 p _ (fpos hn hp)),
    Finset.prod_mul_distrib, hpn]

lemma two_mem (n : ℕ) (hn : 0 < n) (h4 : 4 ≤ n.factorization 2) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.2 ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.ne'⟩

lemma part3 (n : ℕ) (hn : 0 < n) (h4 : 4 ≤ n.factorization 2)
    (hpn : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    32 * (∏ p ∈ n.primeFactors.erase 2, p) ≤ 17 * (∏ p ∈ n.primeFactors.erase 2, (p + 1)) := by
  have h2 := two_mem n hn h4
  have m1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2
  have m2 := Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2
  rw [hprod] at m1
  rw [hpn] at m2
  have h16 : 16 ≤ 2 ^ n.factorization 2 :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) h4
  have hT : 0 < 2 ^ n.factorization 2 := by positivity
  have hXY : 32 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) ≤
      17 * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
    have h16X := Nat.mul_le_mul_right (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) h16
    nlinarith
  have hle : ∏ p ∈ n.primeFactors.erase 2, (p * (1 + p ^ n.factorization p)) ≤
      ∏ p ∈ n.primeFactors.erase 2, ((p + 1) * p ^ n.factorization p) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => term2 p _ (fpos hn (Finset.mem_of_mem_erase hp)))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hle
  have hY : 0 < ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _)
  have key : 32 * (∏ p ∈ n.primeFactors.erase 2, p) *
      (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) ≤
      17 * (∏ p ∈ n.primeFactors.erase 2, (p + 1)) *
      (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) :=
    calc 32 * (∏ p ∈ n.primeFactors.erase 2, p) *
          (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)
        = (∏ p ∈ n.primeFactors.erase 2, p) *
          (32 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)) := by ring
      _ ≤ (∏ p ∈ n.primeFactors.erase 2, p) *
          (17 * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p))) :=
          Nat.mul_le_mul_left _ hXY
      _ = 17 * ((∏ p ∈ n.primeFactors.erase 2, p) *
          (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p))) := by ring
      _ ≤ 17 * ((∏ p ∈ n.primeFactors.erase 2, (p + 1)) *
          (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)) := Nat.mul_le_mul_left _ hle
      _ = 17 * (∏ p ∈ n.primeFactors.erase 2, (p + 1)) *
          (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by ring
  exact Nat.le_of_mul_le_mul_right key hY

lemma part2 (n : ℕ) (hn : 0 < n) (h4 : 4 ≤ n.factorization 2)
    (hpn : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n)
    (h3 : 32 * (∏ p ∈ n.primeFactors.erase 2, p) ≤
      17 * (∏ p ∈ n.primeFactors.erase 2, (p + 1))) :
    48 * n ≤
      17 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) := by
  have h2 := two_mem n hn h4
  have p1 := part1 n hn hpn
  have m1 := Finset.mul_prod_erase n.primeFactors (fun p => p) h2
  have m2 := Finset.mul_prod_erase n.primeFactors (fun p => p + 1) h2
  have hU : 0 < ∏ p ∈ n.primeFactors.erase 2, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos)
  have hPp : ∏ p ∈ n.primeFactors, p = 2 * ∏ p ∈ n.primeFactors.erase 2, p := m1.symm
  have hPq : ∏ p ∈ n.primeFactors, (p + 1) = 3 * ∏ p ∈ n.primeFactors.erase 2, (p + 1) := by
    rw [← m2] <;> norm_num
  rw [hPp, hPq] at p1
  set U := ∏ p ∈ n.primeFactors.erase 2, p with hUdef
  set V := ∏ p ∈ n.primeFactors.erase 2, (p + 1) with hVdef
  set ψ := ∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1)) with hψ
  have key : 48 * n * (2 * U) ≤ 17 * ψ * (2 * U) := by
    calc 48 * n * (2 * U) = 3 * n * (32 * U) := by ring
      _ ≤ 3 * n * (17 * V) := Nat.mul_le_mul_left _ h3
      _ = 17 * (n * (3 * V)) := by ring
      _ = 17 * (ψ * (2 * U)) := by rw [p1]
      _ = 17 * ψ * (2 * U) := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

lemma two' (a b : ℕ) (ha : a = 3 ∨ a = 5 ∨ 7 ≤ a) (hb : b = 3 ∨ b = 5 ∨ 7 ≤ b) (hab : a ≠ b) :
    5 * ((a + 1) * (b + 1)) ≤ 8 * (a * b) := by
  rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;> first | omega | nlinarith

lemma small (O : Finset ℕ) (hO : ∀ p ∈ O, p = 3 ∨ p = 5 ∨ 7 ≤ p) (hc : O.card ≤ 3) :
    17 * ∏ p ∈ O, (p + 1) < 32 * ∏ p ∈ O, p := by
  rcases (show O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ O.card = 3 by omega) with h | h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    have ha := hO a (by simp)
    simp only [Finset.prod_singleton]
    omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    have ha := hO a (by simp)
    have hb := hO b (by simp)
    rw [Finset.prod_pair hab, Finset.prod_pair hab]
    have h2 := two' a b ha hb hab
    have hpos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    nlinarith
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h
    have hx := hO x (by simp)
    have hy := hO y (by simp)
    have hz := hO z (by simp)
    have hnot : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.prod_pair hyz,
      Finset.prod_pair hyz]
    have hpos : 0 < x * (y * z) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    rcases (show 7 ≤ x ∨ 7 ≤ y ∨ 7 ≤ z by omega) with h7 | h7 | h7
    · have h2 := two' y z hy hz hyz
      have h1 : 7 * (x + 1) ≤ 8 * x := by omega
      have := Nat.mul_le_mul h2 h1
      nlinarith
    · have h2 := two' x z hx hz hxz
      have h1 : 7 * (y + 1) ≤ 8 * y := by omega
      have := Nat.mul_le_mul h2 h1
      nlinarith
    · have h2 := two' x y hx hy hxy
      have h1 : 7 * (z + 1) ≤ 8 * z := by omega
      have := Nat.mul_le_mul h2 h1
      nlinarith

lemma part4 (n : ℕ) (hn : 0 < n) (h4 : 4 ≤ n.factorization 2)
    (h3 : 32 * (∏ p ∈ n.primeFactors.erase 2, p) ≤
      17 * (∏ p ∈ n.primeFactors.erase 2, (p + 1))) :
    5 ≤ n.primeFactors.card := by
  have h2 := two_mem n hn h4
  by_contra hlt
  have hcO : (n.primeFactors.erase 2).card ≤ 3 := by
    have := Finset.card_erase_add_one h2
    omega
  have hO : ∀ p ∈ n.primeFactors.erase 2, p = 3 ∨ p = 5 ∨ 7 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hne := Finset.ne_of_mem_erase hp
    obtain ⟨k, hk⟩ := hpp.odd_of_ne_two hne
    have := hpp.two_le
    omega
  have := small _ hO hcO
  omega

end A5E1052R38

open A5E1052R38 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R38.H1 := by
  intro n hn h4 hpn hprod
  have p3 := part3 n hn h4 hpn hprod
  exact ⟨part1 n hn hpn, part2 n hn h4 hpn p3, p3, part4 n hn h4 p3⟩
