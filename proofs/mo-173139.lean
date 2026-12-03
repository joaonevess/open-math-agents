import OMAStatements.S_mo_173139

namespace ZetaAux173139

open OMA.S_mo_173139

noncomputable def ef (i j : Fin 3) (hij : i ≠ j) : Flag where
  p := Pi.single i 1
  l := Pi.single j 1
  p_ne := by
    intro h
    have := congrFun h i
    simp at this
  l_ne := by
    intro h
    have := congrFun h j
    simp at this
  incident := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst hk
      simp [Pi.single_apply, hij]
    · simp [Pi.single_apply, hk]

lemma flag_ext (f f' : Flag) (h1 : f.p = f'.p) (h2 : f.l = f'.l) : f = f' := by
  cases f
  cases f'
  simp_all

def sig : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def vv : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def ww : Equiv.Perm (Fin 3) :=
  ⟨fun i => if i = 0 then 2 else if i = 1 then 0 else 1,
   fun i => if i = 0 then 1 else if i = 1 then 2 else 0, by decide, by decide⟩

lemma vv0 : vv 0 = 1 := by decide
lemma vv2 : vv 2 = 2 := by decide
lemma ww0 : ww 0 = 2 := by decide
lemma ww2 : ww 2 = 1 := by decide

lemma vw : bruhatLE vv ww := by
  unfold bruhatLE vv ww
  decide

lemma g1_mem : ef 1 2 (by decide) ∈ richardson vv ww := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [ef]
    fin_cases i <;> simp_all [vv0, vv2, ww0, ww2, Pi.single_apply]
  · intro i hi
    simp only [ef]
    fin_cases i <;> simp_all [vv0, vv2, ww0, ww2, Pi.single_apply]

lemma g2_mem : ef 2 1 (by decide) ∈ richardson vv ww := by
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [ef]
    fin_cases i <;> simp_all [vv0, vv2, ww0, ww2, Pi.single_apply]
  · intro i hi
    simp only [ef]
    fin_cases i <;> simp_all [vv0, vv2, ww0, ww2, Pi.single_apply]

lemma t1 : translate sig (ef 1 2 (by decide)) = ef 0 2 (by decide) := by
  apply flag_ext
  · funext i
    fin_cases i <;> simp [translate, ef, sig, Pi.single_apply, Equiv.swap_apply_def]
  · funext i
    fin_cases i <;> simp [translate, ef, sig, Pi.single_apply, Equiv.swap_apply_def]

lemma t2 : translate sig (ef 2 1 (by decide)) = ef 2 0 (by decide) := by
  apply flag_ext
  · funext i
    fin_cases i <;> simp [translate, ef, sig, Pi.single_apply, Equiv.swap_apply_def]
  · funext i
    fin_cases i <;> simp [translate, ef, sig, Pi.single_apply, Equiv.swap_apply_def]

end ZetaAux173139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173139.main) := by
  intro h
  obtain ⟨s, t, hst, heq⟩ := h ZetaAux173139.sig ZetaAux173139.vv ZetaAux173139.ww
    ZetaAux173139.vw
  have hf1 : ZetaAux173139.ef 0 2 (by decide) ∈ OMA.S_mo_173139.richardson s t := by
    rw [← heq]
    exact ⟨_, ZetaAux173139.g1_mem, ZetaAux173139.t1⟩
  have hf2 : ZetaAux173139.ef 2 0 (by decide) ∈ OMA.S_mo_173139.richardson s t := by
    rw [← heq]
    exact ⟨_, ZetaAux173139.g2_mem, ZetaAux173139.t2⟩
  obtain ⟨hp1, hl1⟩ := hf1
  obtain ⟨hp2, hl2⟩ := hf2
  have a1 := hp1 0
  have a2 := hl1 2
  have a3 := hp2 2
  have a4 := hl2 0
  simp [ZetaAux173139.ef, Pi.single_apply] at a1 a2 a3 a4
  have hf3 : ZetaAux173139.ef 1 0 (by decide) ∈ OMA.S_mo_173139.richardson s t := by
    refine ⟨?_, ?_⟩
    · intro i hi
      exfalso
      omega
    · intro i hi
      exfalso
      omega
  rw [← heq] at hf3
  obtain ⟨g, hg, hgf⟩ := hf3
  have h1 := congrFun (congrArg OMA.S_mo_173139.Flag.p hgf) 1
  have h2 := hg.1 0 (by decide)
  simp [OMA.S_mo_173139.translate, ZetaAux173139.ef, ZetaAux173139.sig, Pi.single_apply,
    Equiv.swap_apply_def, h2] at h1
