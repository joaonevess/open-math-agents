import OMAStatements.S_oeis_a063909

namespace ZetaAux
open OMA.S_oeis_a063909

lemma below_congr {P Q : ℕ → Prop} (h : ∀ x, P x ↔ Q x) (x : ℕ) : below P x = below Q x := by
  ext y
  simp [below, h]

lemma read_def (P : ℕ → Prop) (o s n x : ℕ) :
    read P o s n x = (P x ∧ n + s = (below P x).card + o) := rfl

lemma map_def (f : ℕ → ℕ) (S : Stream) (n x : ℕ) :
    mapValues f S n x = ∃ y, S n y ∧ f y = x := rfl

lemma read_congr {P Q : ℕ → Prop} (h : ∀ x, P x ↔ Q x) (o s : ℕ) : read P o s = read Q o s := by
  funext n x
  rw [read_def, read_def]
  exact propext (and_congr (h x) (by rw [below_congr h x]))

lemma read11 (P : ℕ → Prop) : read P 1 1 = read P 0 0 := by
  funext n x
  rw [read_def, read_def]
  exact propext (and_congr Iff.rfl (by omega))

lemma occ_read11 (P : ℕ → Prop) (x : ℕ) : occurs (read P 1 1) x ↔ P x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [read_def] at hn
    exact hn.1
  · intro h
    exact ⟨(below P x).card, by rw [read_def]; exact ⟨h, rfl⟩⟩

lemma occ_read00 (P : ℕ → Prop) (x : ℕ) : occurs (read P 0 0) x ↔ P x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [read_def] at hn
    exact hn.1
  · intro h
    exact ⟨(below P x).card, by rw [read_def]; exact ⟨h, rfl⟩⟩

lemma occ_map (f : ℕ → ℕ) (P : ℕ → Prop) (x : ℕ) :
    occurs (mapValues f (read P 1 1)) x ↔ ∃ y, P y ∧ f y = x := by
  constructor
  · rintro ⟨n, hn⟩
    rw [map_def] at hn
    obtain ⟨y, hy, e⟩ := hn
    rw [read_def] at hy
    exact ⟨y, hy.1, e⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨(below P y).card, by rw [map_def]; exact ⟨y, by rw [read_def]; exact ⟨hy, rfl⟩, e⟩⟩

lemma card_below {P Q : ℕ → Prop} (f : ℕ → ℕ)
    (hf : ∀ y z, P y → P z → (y < z ↔ f y < f z))
    (h1 : ∀ y, P y → Q (f y)) (h2 : ∀ x, Q x → ∃ y, P y ∧ f y = x)
    (y : ℕ) (hy : P y) : (below Q (f y)).card = (below P y).card := by
  symm
  apply Finset.card_bij (fun z _ => f z)
  · intro z hz
    simp only [below, Finset.mem_filter, Finset.mem_range] at hz ⊢
    exact ⟨(hf z y hz.2 hy).1 hz.1, h1 z hz.2⟩
  · intro z hz z' hz' h
    simp only [below, Finset.mem_filter, Finset.mem_range] at hz hz'
    rcases lt_trichotomy z z' with h' | h' | h'
    · exact absurd h (ne_of_lt ((hf z z' hz.2 hz'.2).1 h'))
    · exact h'
    · exact absurd h (ne_of_gt ((hf z' z hz'.2 hz.2).1 h'))
  · intro w hw
    simp only [below, Finset.mem_filter, Finset.mem_range] at hw
    obtain ⟨z, hz, rfl⟩ := h2 w hw.2
    exact ⟨z, by simp only [below, Finset.mem_filter, Finset.mem_range]; exact ⟨(hf z y hz hy).2 hw.1, hz⟩, rfl⟩

lemma read_eq_map {P Q : ℕ → Prop} (f : ℕ → ℕ)
    (hf : ∀ y z, P y → P z → (y < z ↔ f y < f z))
    (h1 : ∀ y, P y → Q (f y)) (h2 : ∀ x, Q x → ∃ y, P y ∧ f y = x) :
    read Q 1 1 = mapValues f (read P 1 1) := by
  funext n x
  apply propext
  rw [map_def]
  simp only [read_def]
  constructor
  · rintro ⟨hQ, hn⟩
    obtain ⟨y, hy, rfl⟩ := h2 x hQ
    exact ⟨y, ⟨hy, by rw [← card_below f hf h1 h2 y hy]; exact hn⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact ⟨h1 y hy, by rw [card_below f hf h1 h2 y hy]; exact hn⟩

lemma F1 {p : ℕ} (hp : p.Prime) (hq : (2 * p - 5).Prime) : p % 6 = 5 := by
  have h2 := hp.two_le
  have hq2 := hq.two_le
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 = 2 := by
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    · have hd : 3 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd
      omega
    · have hd : 3 ∣ 2 * p - 5 := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 hd
      omega
    · exact h
  omega

lemma occ_odd (x : ℕ) : occurs oddInput x ↔ (x % 2 = 1 ∧ (2 * x - 5).Prime) :=
  occ_read11 a089255 x

lemma c1 : A = mapValues (fun q => (q + 5) / 2) (read a145471 1 1) := by
  refine read_eq_map (P := a145471) (Q := target) (fun q => (q + 5) / 2) ?_ ?_ ?_
  · rintro y z ⟨hy, p, hp, hpp⟩ ⟨hz, p', hp', hpp'⟩
    omega
  · rintro y ⟨hy, p, hp, hpp⟩
    have e : (y + 5) / 2 = p := by omega
    rw [e]
    refine ⟨hpp, ?_⟩
    have e2 : 2 * p - 5 = y := by omega
    rw [e2]
    exact hy
  · rintro x ⟨hx, hq⟩
    have := hq.two_le
    exact ⟨2 * x - 5, ⟨hq, x, by omega, hx⟩, by omega⟩

lemma c2 : A = mapValues (fun k => 6 * k + 5) (read a145487 1 1) := by
  refine read_eq_map (P := a145487) (Q := target) (fun k => 6 * k + 5) ?_ ?_ ?_
  · intro y z _ _
    omega
  · rintro k ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have e : 2 * (6 * k + 5) - 5 = 12 * k + 5 := by omega
    rw [e]
    exact h2
  · rintro x ⟨hx, hq⟩
    have h6 := F1 hx hq
    refine ⟨(x - 5) / 6, ⟨?_, ?_⟩, by omega⟩
    · have e : 6 * ((x - 5) / 6) + 5 = x := by omega
      rw [e]; exact hx
    · have e : 12 * ((x - 5) / 6) + 5 = 2 * x - 5 := by omega
      rw [e]; exact hq

lemma c3 : A = selectPrimes oddInput := by
  show read target 1 1 = read (fun x => x.Prime ∧ occurs oddInput x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_odd]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    exact ⟨hx, by omega, hq⟩
  · rintro ⟨hx, -, hq⟩
    exact ⟨hx, hq⟩

lemma c4 : A = selectPrimes (mapValues (fun u => u + 2) (read a119681 1 1)) := by
  show read target 1 1 = read
    (fun x => x.Prime ∧ occurs (mapValues (fun u => u + 2) (read a119681 1 1)) x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_map]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    refine ⟨hx, x - 2, ⟨by omega, ?_⟩, by omega⟩
    have e : 2 * (x - 2) - 1 = 2 * x - 5 := by omega
    rw [e]; exact hq
  · rintro ⟨hx, y, ⟨hy2, hy⟩, hyx⟩
    have hyx' : y + 2 = x := hyx
    subst hyx'
    refine ⟨hx, ?_⟩
    have e : 2 * (y + 2) - 5 = 2 * y - 1 := by omega
    rw [e]; exact hy

lemma c5 : A = selectPrimes (mapValues (fun k => 2 * k + 3) (read a005098 1 1)) := by
  show read target 1 1 = read
    (fun x => x.Prime ∧ occurs (mapValues (fun k => 2 * k + 3) (read a005098 1 1)) x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_map]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    refine ⟨hx, (x - 3) / 2, ?_, by omega⟩
    have e : 4 * ((x - 3) / 2) + 1 = 2 * x - 5 := by omega
    show (4 * ((x - 3) / 2) + 1).Prime
    rw [e]; exact hq
  · rintro ⟨hx, k, hk, hkx⟩
    have hkx' : 2 * k + 3 = x := hkx
    subst hkx'
    refine ⟨hx, ?_⟩
    have hk' : (4 * k + 1).Prime := hk
    have e : 2 * (2 * k + 3) - 5 = 4 * k + 1 := by omega
    rw [e]; exact hk'

lemma c6 : A = selectPrimes (mapValues (fun q => (q + 5) / 2) (read a002144 1 1)) := by
  show read target 1 1 = read
    (fun x => x.Prime ∧ occurs (mapValues (fun q => (q + 5) / 2) (read a002144 1 1)) x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_map]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    exact ⟨hx, 2 * x - 5, ⟨hq, by omega⟩, by omega⟩
  · rintro ⟨hx, q, ⟨hq, hq4⟩, hqx⟩
    have hqx' : (q + 5) / 2 = x := hqx
    refine ⟨hx, ?_⟩
    have e : 2 * x - 5 = q := by omega
    rw [e]; exact hq

lemma c7 : A = intersect oddInput (read a042988 0 0) := by
  show read target 1 1 = read (fun x => occurs oddInput x ∧ occurs (read a042988 0 0) x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_odd, occ_read00]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    have h7 : x % 7 ≠ 6 := by
      intro h
      have hd : 7 ∣ 2 * x - 5 := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 hd
      omega
    exact ⟨⟨by omega, hq⟩, hx, h7⟩
  · rintro ⟨⟨-, hq⟩, hx, -⟩
    exact ⟨hx, hq⟩

lemma c8 : A = intersect (read a003627 1 1) oddInput := by
  show read target 1 1 = read (fun x => occurs (read a003627 1 1) x ∧ occurs oddInput x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_odd, occ_read11]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    exact ⟨⟨hx, by omega⟩, by omega, hq⟩
  · rintro ⟨⟨hx, -⟩, -, hq⟩
    exact ⟨hx, hq⟩

lemma c9 : A = intersect (read a007528 1 1) oddInput := by
  show read target 1 1 = read (fun x => occurs (read a007528 1 1) x ∧ occurs oddInput x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_odd, occ_read11]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    exact ⟨⟨hx, by omega⟩, by omega, hq⟩
  · rintro ⟨⟨hx, -⟩, -, hq⟩
    exact ⟨hx, hq⟩

lemma cube_root (a p : ℕ) (hp : p.Prime) (h3 : p % 3 = 2) :
    ∃ x : ZMod p, x ^ 3 = (a : ZMod p) := by
  have := Fact.mk hp
  have h2 := hp.two_le
  by_cases h0 : (a : ZMod p) = 0
  · exact ⟨0, by rw [h0]; norm_num⟩
  · refine ⟨(a : ZMod p) ^ ((2 * p - 1) / 3), ?_⟩
    have e : ((a : ZMod p) ^ ((2 * p - 1) / 3)) ^ 3 = (a : ZMod p) ^ (2 * (p - 1) + 1) := by
      rw [← pow_mul]
      congr 1
      omega
    rw [e, pow_succ, pow_mul', ZMod.pow_card_sub_one_eq_one h0]
    simp

lemma c10 (a : ℕ) : A = intersect (read (cubePrimes a) 1 1) oddInput := by
  show read target 1 1 = read (fun x => occurs (read (cubePrimes a) 1 1) x ∧ occurs oddInput x) 0 0
  rw [read11]
  refine read_congr (fun x => ?_) 0 0
  rw [occ_odd, occ_read11]
  constructor
  · rintro ⟨hx, hq⟩
    have h6 := F1 hx hq
    exact ⟨⟨hx, cube_root a x hx (by omega)⟩, by omega, hq⟩
  · rintro ⟨⟨hx, -⟩, -, hq⟩
    exact ⟨hx, hq⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a063909.main := by
  unfold OMA.S_oeis_a063909.Statement
  exact ⟨ZetaAux.c1, ZetaAux.c2, ZetaAux.c3, ZetaAux.c4, ZetaAux.c5, ZetaAux.c6,
    ZetaAux.c7, ZetaAux.c8, ZetaAux.c9, fun a _ => ZetaAux.c10 a⟩
