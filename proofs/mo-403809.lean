import OMAStatements.S_mo_403809

namespace ZetaAux

open Tropical Filter Topology

variable {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
  [Semiring S]

omit [AddCancelCommMonoid A] [IsOrderedAddMonoid A] [Semiring S] in
theorem coe_min (a b : A) : min (a : WithTop A) (b : WithTop A) = ((min a b : A) : WithTop A) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (WithTop.coe_le_coe.2 h)]
  · rw [min_eq_right h, min_eq_right (WithTop.coe_le_coe.2 h)]

theorem admissible_of_hom (F : Tropical (WithTop A) →+* S) :
    OMA.S_mo_403809.Admissible (fun a : A => F (trop (a : WithTop A))) := by
  refine ⟨?_, ?_, ?_⟩
  · have : trop ((0 : A) : WithTop A) = (1 : Tropical (WithTop A)) := rfl
    simp only [this, map_one]
  · intro a b
    have : trop (((a + b : A)) : WithTop A) = trop (a : WithTop A) * trop (b : WithTop A) := rfl
    simp only [this, map_mul]
  · intro a b hab
    have : trop (a : WithTop A) + trop (b : WithTop A) = trop (a : WithTop A) := by
      show trop (min (a : WithTop A) (b : WithTop A)) = _
      rw [min_eq_left (WithTop.coe_le_coe.2 hab)]
    rw [← map_add, this]

theorem hom_ext {F G : Tropical (WithTop A) →+* S}
    (h : ∀ a : A, F (trop (a : WithTop A)) = G (trop (a : WithTop A))) : F = G := by
  refine RingHom.ext fun x => ?_
  have hx : x = trop (untrop x) := rfl
  rw [hx]
  generalize untrop x = u
  induction u using WithTop.recTopCoe with
  | top =>
    have h0 : (trop (⊤ : WithTop A)) = (0 : Tropical (WithTop A)) := rfl
    rw [h0, map_zero, map_zero]
  | coe a => exact h a

noncomputable def extF (f : A → S) : WithTop A → S :=
  fun u => WithTop.recTopCoe (C := fun _ => S) 0 f u

theorem extF_top (f : A → S) : extF f ⊤ = 0 := rfl

theorem extF_coe (f : A → S) (a : A) : extF f (a : WithTop A) = f a := rfl

theorem exists_hom {f : A → S} (hf : OMA.S_mo_403809.Admissible f) :
    ∃ F : Tropical (WithTop A) →+* S, (∀ a : A, F (trop (a : WithTop A)) = f a) := by
  refine ⟨{ toFun := fun x => extF f (untrop x)
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, fun a => rfl⟩
  · show extF f ((0 : A) : WithTop A) = 1
    rw [extF_coe]; exact hf.1
  · intro x y
    show extF f (untrop x + untrop y) = extF f (untrop x) * extF f (untrop y)
    generalize untrop x = u
    generalize untrop y = v
    induction u using WithTop.recTopCoe with
    | top => simp [extF_top]
    | coe a =>
      induction v using WithTop.recTopCoe with
      | top => simp [extF_top]
      | coe b => rw [← WithTop.coe_add, extF_coe, extF_coe, extF_coe]; exact hf.2.1 a b
  · exact extF_top f
  · intro x y
    show extF f (min (untrop x) (untrop y)) = extF f (untrop x) + extF f (untrop y)
    generalize untrop x = u
    generalize untrop y = v
    induction u using WithTop.recTopCoe with
    | top => simp [extF_top]
    | coe a =>
      induction v using WithTop.recTopCoe with
      | top => simp [extF_top]
      | coe b =>
        rw [coe_min, extF_coe, extF_coe, extF_coe]
        rcases le_total a b with h | h
        · rw [min_eq_left h]; exact (hf.2.2 a b h).symm
        · rw [min_eq_right h, add_comm]; exact (hf.2.2 b a h).symm

theorem continuous_extF [TopologicalSpace A] [OrderTopology A] [NoMaxOrder A] [TopologicalSpace S]
    {f : A → S} (hc : Continuous f) (ht : Tendsto f atTop (𝓝 0)) : Continuous (extF f) := by
  rw [continuous_iff_continuousAt]
  intro u
  induction u using WithTop.recTopCoe with
  | top =>
    rw [ContinuousAt, extF_top]
    refine (nhds_top_basis.tendsto_left_iff).2 fun U hU => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually hU)
    refine ⟨(N : WithTop A), WithTop.coe_lt_top N, ?_⟩
    intro x hx
    induction x using WithTop.recTopCoe with
    | top => rw [extF_top]; exact mem_of_mem_nhds hU
    | coe b =>
      rw [extF_coe]
      exact hN b (WithTop.coe_lt_coe.1 hx).le
  | coe a =>
    have h1 : extF f ∘ (WithTop.some : A → WithTop A) = f := rfl
    have h2 : ContinuousAt (extF f ∘ (WithTop.some : A → WithTop A)) a := by
      rw [h1]; exact hc.continuousAt
    exact WithTop.isOpenEmbedding_coe.continuousAt_iff.1 h2

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  constructor
  · constructor
    · intro hf
      obtain ⟨F, hF⟩ := ZetaAux.exists_hom hf
      exact ⟨F, hF, fun G hG => ZetaAux.hom_ext (fun a => by rw [hG a, hF a])⟩
    · rintro ⟨F, hF, -⟩
      have : (fun a : A => F (Tropical.trop (a : WithTop A))) = f := funext hF
      rw [← this]
      exact ZetaAux.admissible_of_hom F
  · constructor
    · rintro ⟨hf, hc, ht⟩
      obtain ⟨F, hF⟩ := ZetaAux.exists_hom hf
      have hFe : (fun x : WithTop A => F (Tropical.trop x)) = ZetaAux.extF f := by
        funext x
        induction x using WithTop.recTopCoe with
        | top =>
          show F 0 = 0
          exact map_zero F
        | coe a => exact hF a
      refine ⟨F, ⟨hF, ?_⟩, fun G hG => ZetaAux.hom_ext (fun a => by rw [hG.1 a, hF a])⟩
      rw [hFe]
      exact ZetaAux.continuous_extF hc ht
    · rintro ⟨F, ⟨hF, hcont⟩, -⟩
      have hfe : f = (fun x : WithTop A => F (Tropical.trop x)) ∘ (WithTop.some : A → WithTop A) :=
        funext fun a => (hF a).symm
      have hadm : OMA.S_mo_403809.Admissible f := by
        have : (fun a : A => F (Tropical.trop (a : WithTop A))) = f := funext hF
        rw [← this]
        exact ZetaAux.admissible_of_hom F
      refine ⟨hadm, ?_, ?_⟩
      · rw [hfe]
        exact hcont.comp WithTop.continuous_coe
      · have h1 : Filter.Tendsto (fun x : WithTop A => F (Tropical.trop x)) (nhds ⊤)
            (nhds (F (Tropical.trop ⊤))) := hcont.tendsto ⊤
        have h0 : F (Tropical.trop (⊤ : WithTop A)) = 0 := map_zero F
        rw [h0] at h1
        have h2 : Filter.Tendsto (WithTop.some : A → WithTop A) Filter.atTop (nhds ⊤) :=
          (WithTop.tendsto_nhds_top_iff _).2 fun i =>
            (Filter.eventually_gt_atTop i).mono fun a ha => WithTop.coe_lt_coe.2 ha
        rw [hfe]
        exact h1.comp h2
