import OMAStatements.S_mo_156128

namespace ZetaAux

open OMA.S_mo_156128

/-- Running count of integers in `[1, x]` coprime to `n`. -/
def cum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => cum n x + if Nat.Coprime (x + 1) n then 1 else 0

theorem cnt_eq (n x : ℕ) : cnt n x = cum n x := by
  induction x with
  | zero => simp [cnt, cum]
  | succ x ih =>
    have h1 : cnt n (x + 1) = cnt n x + if Nat.Coprime (x + 1) n then 1 else 0 := by
      unfold cnt
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_Icc_succ_top (by omega)]
    rw [h1, ih]
    rfl

theorem gen (e P ph B w : ℕ) (hP : primorial e = P) (hph : Nat.totient P = ph)
    (hall : ∀ x < P, P * cum P x ≤ x * ph + B) (hw1 : 1 ≤ w) (hw2 : w < P)
    (hwB : P * cum P w = w * ph + B) :
    (∃ x ∈ Finset.Icc 1 (primorial e - 1), dev (primorial e) x = (B : ℤ)) ∧
      ∀ x ∈ Finset.Icc 1 (primorial e - 1), dev (primorial e) x ≤ (B : ℤ) := by
  subst hP
  refine ⟨⟨w, Finset.mem_Icc.2 ⟨hw1, by omega⟩, ?_⟩, fun x hx => ?_⟩
  · unfold dev
    rw [cnt_eq, hph]
    have h := hwB
    zify at h
    linarith
  · have hx' := Finset.mem_Icc.1 hx
    unfold dev
    rw [cnt_eq, hph]
    have h := hall x (by omega)
    zify at h
    linarith

theorem p2 : primorial 2 = 2 := by decide +kernel
theorem p3 : primorial 3 = 6 := by decide +kernel
theorem p5 : primorial 5 = 30 := by decide +kernel
theorem p7 : primorial 7 = 210 := by decide +kernel
theorem p11 : primorial 11 = 2310 := by decide +kernel

theorem t2 : Nat.totient 2 = 1 := by decide +kernel
theorem t6 : Nat.totient 6 = 2 := by decide +kernel
theorem t30 : Nat.totient 30 = 8 := by decide +kernel
theorem t210 : Nat.totient 210 = 48 := by decide +kernel
theorem t2310 : Nat.totient 2310 = 480 := by decide +kernel

theorem a2 : ∀ x < 2, 2 * cum 2 x ≤ x * 1 + 1 := by decide +kernel
theorem a6 : ∀ x < 6, 6 * cum 6 x ≤ x * 2 + 4 := by decide +kernel
theorem a30 : ∀ x < 30, 30 * cum 30 x ≤ x * 8 + 28 := by decide +kernel
theorem a210 : ∀ x < 210, 210 * cum 210 x ≤ x * 48 + 318 := by decide +kernel
theorem a2310 : ∀ x < 2310, 2310 * cum 2310 x ≤ x * 480 + 5820 := by decide +kernel

theorem w2 : 2 * cum 2 1 = 1 * 1 + 1 := by decide +kernel
theorem w6 : 6 * cum 6 1 = 1 * 2 + 4 := by decide +kernel
theorem w30 : 30 * cum 30 19 = 19 * 8 + 28 := by decide +kernel
theorem w210 : 210 * cum 210 199 = 199 * 48 + 318 := by decide +kernel
theorem w2310 : 2310 * cum 2310 113 = 113 * 480 + 5820 := by decide +kernel

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · simpa using ZetaAux.gen 2 2 1 1 1 ZetaAux.p2 ZetaAux.t2 ZetaAux.a2 (by norm_num) (by norm_num)
      ZetaAux.w2
  · simpa using ZetaAux.gen 3 6 2 4 1 ZetaAux.p3 ZetaAux.t6 ZetaAux.a6 (by norm_num) (by norm_num)
      ZetaAux.w6
  · simpa using ZetaAux.gen 5 30 8 28 19 ZetaAux.p5 ZetaAux.t30 ZetaAux.a30 (by norm_num)
      (by norm_num) ZetaAux.w30
  · simpa using ZetaAux.gen 7 210 48 318 199 ZetaAux.p7 ZetaAux.t210 ZetaAux.a210 (by norm_num)
      (by norm_num) ZetaAux.w210
  · simpa using ZetaAux.gen 11 2310 480 5820 113 ZetaAux.p11 ZetaAux.t2310 ZetaAux.a2310
      (by norm_num) (by norm_num) ZetaAux.w2310
