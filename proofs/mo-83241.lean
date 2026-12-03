import OMAStatements.S_mo_83241

open OMA.S_mo_83241

namespace ZetaAux83241

theorem pow_add_one (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type) [CommRing R] [Algebra k R] (x : R) : (x + 1) ^ p = x ^ p + 1 := by
  have hp : (p : R) = 0 := by
    have := congrArg (algebraMap k R) (CharP.cast_eq_zero k p)
    rwa [map_natCast, map_zero] at this
  have := add_pow_prime_eq (Fact.out : p.Prime) x (1 : R)
  rw [this, hp]
  simp

def shiftEquiv (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type) [CommRing R] [Algebra k R] : Alpha p R ≃ Mu p R where
  toFun x := ⟨x.1 + 1, by
    have h1 := pow_add_one k p R x.1
    have h2 := x.2
    rw [h1, h2]; simp⟩
  invFun y := ⟨y.1 - 1, by
    have h1 := pow_add_one k p R (y.1 - 1)
    have h2 := y.2
    rw [sub_add_cancel] at h1
    rw [h2] at h1
    linear_combination -h1⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp

theorem part1 (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Nonempty (PointsEquiv k p) :=
  ⟨⟨fun R _ _ => shiftEquiv k p R, by
    intro R S _ _ _ _ f x
    simp [shiftEquiv]⟩⟩


abbrev T := DualNumber (ZMod 2)

theorem eps_alpha : (DualNumber.eps : T) ^ 2 = 0 := by
  rw [pow_two]; exact DualNumber.eps_mul_eps

/-- the map `T → S` sending `ε` to a given square-zero element. -/
noncomputable def lift2 (S : Type) [CommRing S] [Algebra (ZMod 2) S] (x : Alpha 2 S) : T →ₐ[ZMod 2] S :=
  DualNumber.lift ⟨(Algebra.ofId (ZMod 2) S, x.1), by rw [← pow_two]; exact x.2, fun _ => Commute.all _ _⟩

theorem lift2_eps (S : Type) [CommRing S] [Algebra (ZMod 2) S] (x : Alpha 2 S) :
    lift2 S x DualNumber.eps = x.1 := by
  unfold lift2
  exact DualNumber.lift_apply_eps _

theorem formula (E : PointsEquiv (ZMod 2) 2) :
    ∃ b : ZMod 2, ∀ (S : Type) [CommRing S] [Algebra (ZMod 2) S] (x : Alpha 2 S),
      (E.equiv S x).val = 1 + algebraMap (ZMod 2) S b * x.1 := by
  set u : T := (E.equiv T ⟨DualNumber.eps, eps_alpha⟩).val with hu
  have hu2 : u ^ 2 = 1 := (E.equiv T ⟨DualNumber.eps, eps_alpha⟩).property
  have ha : u.fst = 1 := by
    have h1 : u.fst * u.fst = 1 := by
      have := congrArg TrivSqZeroExt.fst hu2
      rw [pow_two] at this
      simpa using this
    have key : ∀ a : ZMod 2, a * a = 1 → a = 1 := by decide
    exact key _ h1
  refine ⟨u.snd, ?_⟩
  intro S _ _ x
  have h := E.natural T S (lift2 S x) ⟨DualNumber.eps, eps_alpha⟩
  have hf : (lift2 S x) (DualNumber.eps : T) = x.1 := lift2_eps S x
  have hx : (⟨(lift2 S x) (DualNumber.eps : T), by
      rw [← map_pow, eps_alpha, map_zero]⟩ : Alpha 2 S) = x := Subtype.ext hf
  rw [hx] at h
  rw [← h]
  have : (lift2 S x) u = (Algebra.ofId (ZMod 2) S) u.fst + (Algebra.ofId (ZMod 2) S) u.snd * x.1 := by
    unfold lift2
    rw [DualNumber.lift_apply_apply]
  show (lift2 S x) u = _
  rw [this, ha]
  simp


theorem eps_ne : (DualNumber.eps : T) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this

abbrev S2 := DualNumber T

theorem two_zero : (2 : S2) = 0 := by
  have h1 : (2 : S2) = algebraMap (ZMod 2) S2 2 := (map_ofNat _ 2).symm
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h1, h2, map_zero]

theorem part2 : ¬ ∃ E : PointsEquiv (ZMod 2) 2, RespectsLaw E := by
  rintro ⟨E, hE⟩
  obtain ⟨b, hb⟩ := formula E
  have hb' : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hb' b with h0 | h1
  · have e1 := hb T ⟨DualNumber.eps, eps_alpha⟩
    have e2 := hb T ⟨0, by simp⟩
    have h3 : E.equiv T ⟨DualNumber.eps, eps_alpha⟩ = E.equiv T ⟨0, by simp⟩ := by
      apply Subtype.ext
      rw [e1, e2, h0]
      simp
    have h4 := congrArg Subtype.val ((E.equiv T).injective h3)
    exact eps_ne h4
  · subst h1
    let ex : S2 := TrivSqZeroExt.inl (DualNumber.eps : T)
    let ey : S2 := DualNumber.eps
    have hx2 : ex ^ 2 = 0 := by
      show (TrivSqZeroExt.inl (DualNumber.eps : T)) ^ 2 = 0
      rw [pow_two, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps]; simp
    have hy2 : ey ^ 2 = 0 := by
      show (DualNumber.eps : S2) ^ 2 = 0
      rw [pow_two]; exact DualNumber.eps_mul_eps
    have hz2 : (ex + ey) ^ 2 = 0 := by
      linear_combination hx2 + hy2 + (ex * ey) * two_zero
    have hlaw := hE S2 ⟨ex, hx2⟩ ⟨ey, hy2⟩ ⟨ex + ey, hz2⟩ rfl
    rw [hb S2 ⟨ex + ey, hz2⟩, hb S2 ⟨ex, hx2⟩, hb S2 ⟨ey, hy2⟩] at hlaw
    simp only [map_one, one_mul] at hlaw
    have hxy : ex * ey = 0 := by linear_combination -hlaw
    have := congrArg TrivSqZeroExt.snd hxy
    have h5 : (ex * ey).snd = (DualNumber.eps : T) := by
      show (TrivSqZeroExt.inl (DualNumber.eps : T) * TrivSqZeroExt.inr (1 : T) : S2).snd = _
      rw [TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one]
    rw [h5] at this
    exact eps_ne (by simpa using this)

end ZetaAux83241

theorem OMA.solution : type_of% @OMA.S_mo_83241.main :=
  ⟨fun k _ p _ _ => ZetaAux83241.part1 k p, ZetaAux83241.part2⟩
