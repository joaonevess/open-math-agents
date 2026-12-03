import OMAStatements.S_mo_309522

namespace ZetaAux
open OMA.S_mo_309522

lemma D_mul {d : ℕ} (k : Fin d) {b f : Space d → ℂ} {x : Space d}
    (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f x) :
    D k (b * f) x = b x * D k f x + f x * D k b x := by
  unfold D
  have := (hb.hasFDerivAt.mul hf.hasFDerivAt).fderiv
  rw [this]
  simp

lemma comm_eq {d : ℕ} (k : Fin d) {b a f : Space d → ℂ} {x : Space d}
    (hb : DifferentiableAt ℝ b x) (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) :
    comm k b a f x = -2 * b x * D k a x * f x := by
  have haf : DifferentiableAt ℝ (a * f) x := ha.mul hf
  have hbf : DifferentiableAt ℝ (b * f) x := hb.mul hf
  have h1 := D_mul k hb hf
  have h2 := D_mul k ha hf
  have h3 := D_mul k hb haf
  simp only [OMA.S_mo_309522.comm, OMA.S_mo_309522.L, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  rw [h1, h3, h2]
  simp only [Pi.mul_apply]
  ring

lemma D_diff {d : ℕ} (k : Fin d) {g : Space d → ℂ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (D k g) := by
  have h := hg.fderiv_right (m := 1) (by norm_num)
  exact h.clm_apply contDiff_const

lemma D_sum {d : ℕ} (k : Fin d) {A : Fin d → Space d → ℂ} {x : Space d}
    (h : ∀ i, DifferentiableAt ℝ (A i) x) :
    D k (fun y => ∑ i, A i y) x = ∑ i, D k (A i) x := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => h i)]
  simp
end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
  intro d k W f hW hf _ w S V x
  have hw : ∀ i, ContDiff ℝ 2 (w i) := fun i =>
    Complex.ofRealCLM.contDiff.comp (hW i)
  have hwd : ∀ i, DifferentiableAt ℝ (w i) x := fun i =>
    ((hw i).differentiable (by norm_num)).differentiableAt
  have hDd : ∀ i, DifferentiableAt ℝ (OMA.S_mo_309522.D i (w i)) x := fun i =>
    ((ZetaAux.D_diff i (hw i)).differentiable (by norm_num)).differentiableAt
  have hfd : DifferentiableAt ℝ f x :=
    (hf.differentiable (by simp)).differentiableAt
  have hSd : DifferentiableAt ℝ S x := by
    simp only [S]
    exact DifferentiableAt.fun_sum (fun i _ => (hwd i).pow 2)
  have hVd : DifferentiableAt ℝ V x := by
    simp only [V]
    exact DifferentiableAt.fun_sum (fun i _ => hDd i)
  rw [ZetaAux.comm_eq k (hwd k) hSd hfd, ZetaAux.comm_eq k (hwd k) hVd hfd]
  have hDV : OMA.S_mo_309522.D k V x = ∑ i, OMA.S_mo_309522.D k (OMA.S_mo_309522.D i (w i)) x :=
    ZetaAux.D_sum k hDd
  rw [← hDV]
  ring
