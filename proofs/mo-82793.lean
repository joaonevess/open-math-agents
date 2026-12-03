import OMAStatements.S_mo_82793

open scoped Matrix

namespace ZetaAux82793

variable {R : Type} [CommRing R]

def Mt (k : ℕ) (a b : R) (m : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![(OMA.S_mo_82793.coef k (m + 2) a b).1, (OMA.S_mo_82793.coef k (m + 2) a b).2; 1, 0]

def Rp (k : ℕ) (a b : R) (m : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | j + 1 => Mt k a b (m + j) * Rp k a b m j

def Vv (f : ℕ → R) (m : ℕ) : Fin 2 → R := ![f (m + 1), f m]

lemma Mt_period {k : ℕ} (hk : 0 < k) (a b : R) (m : ℕ) : Mt k a b (m + k) = Mt k a b m := by
  unfold Mt OMA.S_mo_82793.coef
  have : (m + k + 2) % k = (m + 2) % k := by
    rw [show m + k + 2 = (m + 2) + k by ring, Nat.add_mod_right]
  rw [this]

lemma Rp_period {k : ℕ} (hk : 0 < k) (a b : R) (m j : ℕ) :
    Rp k a b (m + k) j = Rp k a b m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Rp]
    rw [ih, show m + k + j = m + j + k by ring, Mt_period hk]

lemma Rp_shift (k : ℕ) (a b : R) (m j : ℕ) :
    Rp k a b m (j + 1) = Rp k a b (m + 1) j * Mt k a b m := by
  induction j generalizing m with
  | zero => simp [Rp]
  | succ j ih =>
    have h1 : Rp k a b m (j + 1 + 1) = Mt k a b (m + (j + 1)) * Rp k a b m (j + 1) := rfl
    have h2 : Rp k a b (m + 1) (j + 1) = Mt k a b (m + 1 + j) * Rp k a b (m + 1) j := rfl
    rw [h1, ih, h2, Matrix.mul_assoc,
      show m + (j + 1) = m + 1 + j by ring]

lemma Rp_succ_left {k' : ℕ} (a b : R) (m : ℕ) :
    Rp (k' + 1) a b (m + 1) (k' + 1) = Mt (k' + 1) a b m * Rp (k' + 1) a b (m + 1) k' := by
  have h2 : Rp (k' + 1) a b (m + 1) (k' + 1)
      = Mt (k' + 1) a b (m + 1 + k') * Rp (k' + 1) a b (m + 1) k' := rfl
  rw [h2, show m + 1 + k' = m + (k' + 1) by ring, Mt_period (Nat.succ_pos k')]

lemma trace_inv {k' : ℕ} (a b : R) (m : ℕ) :
    Matrix.trace (Rp (k' + 1) a b (m + 1) (k' + 1)) = Matrix.trace (Rp (k' + 1) a b m (k' + 1)) := by
  rw [Rp_succ_left, Rp_shift, Matrix.trace_mul_comm]

lemma det_inv {k' : ℕ} (a b : R) (m : ℕ) :
    Matrix.det (Rp (k' + 1) a b (m + 1) (k' + 1)) = Matrix.det (Rp (k' + 1) a b m (k' + 1)) := by
  rw [Rp_succ_left, Rp_shift, Matrix.det_mul_comm]

lemma trace_const {k' : ℕ} (a b : R) (m : ℕ) :
    Matrix.trace (Rp (k' + 1) a b m (k' + 1)) = Matrix.trace (Rp (k' + 1) a b 0 (k' + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [trace_inv, ih]

lemma det_const {k' : ℕ} (a b : R) (m : ℕ) :
    Matrix.det (Rp (k' + 1) a b m (k' + 1)) = Matrix.det (Rp (k' + 1) a b 0 (k' + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [det_inv, ih]

lemma cayley (P : Matrix (Fin 2) (Fin 2) R) :
    P * P = Matrix.trace P • P - Matrix.det P • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

lemma Vv_step (k : ℕ) (a b : R) (f : ℕ → R)
    (hf : ∀ n, 2 ≤ n → f n = (OMA.S_mo_82793.coef k n a b).1 * f (n - 1)
      + (OMA.S_mo_82793.coef k n a b).2 * f (n - 2)) (m : ℕ) :
    Vv f (m + 1) = Mt k a b m *ᵥ Vv f m := by
  have h := hf (m + 2) (by omega)
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : m + 2 - 2 = m := by omega
  rw [e1, e2] at h
  ext i
  fin_cases i
  · simp [Vv, Mt, Matrix.mulVec, dotProduct, h]
  · simp [Vv, Mt]

lemma Vv_iter (k : ℕ) (a b : R) (f : ℕ → R)
    (hf : ∀ n, 2 ≤ n → f n = (OMA.S_mo_82793.coef k n a b).1 * f (n - 1)
      + (OMA.S_mo_82793.coef k n a b).2 * f (n - 2)) (m j : ℕ) :
    Vv f (m + j) = Rp k a b m j *ᵥ Vv f m := by
  induction j with
  | zero => simp [Rp]
  | succ j ih =>
    have h1 : Vv f (m + (j + 1)) = Vv f ((m + j) + 1) := rfl
    rw [h1, Vv_step k a b f hf, ih, Matrix.mulVec_mulVec]
    rfl

end ZetaAux82793

theorem OMA.solution : type_of% @OMA.S_mo_82793.main := by
  intro k hk R _ a b
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨Matrix.trace (ZetaAux82793.Rp (k' + 1) a b 0 (k' + 1)),
    -Matrix.det (ZetaAux82793.Rp (k' + 1) a b 0 (k' + 1)), ?_⟩
  intro f hf n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 * (k' + 1) + 1 := ⟨n - 2 * (k' + 1) - 1, by omega⟩
  have e1 : t + 2 * (k' + 1) + 1 - (k' + 1) = t + (k' + 1) + 1 := by omega
  have e2 : t + 2 * (k' + 1) + 1 - 2 * (k' + 1) = t + 1 := by omega
  have e3 : t + 2 * (k' + 1) + 1 = t + (k' + 1) + (k' + 1) + 1 := by ring
  rw [e1, e2, e3]
  have hV1 := ZetaAux82793.Vv_iter (k' + 1) a b f hf t (k' + 1)
  have hV2 := ZetaAux82793.Vv_iter (k' + 1) a b f hf (t + (k' + 1)) (k' + 1)
  rw [ZetaAux82793.Rp_period (Nat.succ_pos k')] at hV2
  have hV3 : ZetaAux82793.Vv f (t + (k' + 1) + (k' + 1))
      = (ZetaAux82793.Rp (k' + 1) a b t (k' + 1) * ZetaAux82793.Rp (k' + 1) a b t (k' + 1))
        *ᵥ ZetaAux82793.Vv f t := by
    rw [hV2, hV1, Matrix.mulVec_mulVec]
  rw [ZetaAux82793.cayley, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← hV1, ZetaAux82793.trace_const, ZetaAux82793.det_const] at hV3
  have := congrFun hV3 0
  simp only [ZetaAux82793.Vv, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at this
  rw [this]
  ring
