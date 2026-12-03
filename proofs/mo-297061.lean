import OMAStatements.S_mo_297061

open OMA.S_mo_297061

theorem OMA.solution : type_of% @OMA.S_mo_297061.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    constructor
    · intro hf
      have hb : Computable₂ (fun a b : ℕ => a == b) := Primrec.beq.to_comp
      exact hb.comp (hf.comp Computable.fst) Computable.snd
    · intro hg
      have hp : Partrec₂ (fun (x : ℕ) (n : ℕ) => (Part.some (f x == n) : Part Bool)) := hg.partrec
      have h := Partrec.rfind hp
      refine h.of_eq_tot (fun x => ?_)
      refine Nat.mem_rfind.2 ⟨by simp, ?_⟩
      intro m hm
      have : f x ≠ m := Nat.ne_of_gt hm
      simp [this]
  · intro x y
    unfold oneBitGraph
    constructor
    · intro h
      have h' : y.bitIndices = [x] := by simpa using h
      have := Nat.sum_map_two_pow_bitIndices y
      rw [h'] at this
      simpa using this
    · rintro rfl
      simp
  · intro c k
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
    have hpos : (0 : ℝ) < 1 / (2 * c + 1) := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hpos))
    have h1 := hN (N + 1) (by omega)
    refine ⟨2 ^ N, ?_⟩
    rw [Nat.size_pow, Nat.size_pow]
    have h2 : ((N + 1 : ℕ) : ℝ) ^ k / 2 ^ (N + 1) < 1 / (2 * c + 1) := h1
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
    have h3 : (c : ℝ) * ((N + 1 : ℕ) : ℝ) ^ k < 2 ^ N := by
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ k := by positivity
      rw [pow_succ] at h2
      nlinarith
    have h4 : c * (N + 1) ^ k < 2 ^ N := by exact_mod_cast h3
    omega
