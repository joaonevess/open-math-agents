import OMAStatements.S_mo_117877

namespace ZetaAux
open OMA.S_mo_117877

lemma bdd_nat (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨S, hS, -, rfl⟩
  calc S.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hS
    _ = n := by simp

lemma bdd_mod (n : ℕ) [NeZero n] :
    BddAbove {k : ℕ | ∃ S : Finset (ZMod n), APFreeMod n S ∧ S.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨S, -, rfl⟩
  calc S.card ≤ Fintype.card (ZMod n) := Finset.card_le_univ S
    _ = n := ZMod.card n

lemma part1 (n : ℕ) (hn : 1 ≤ n) : e3Mod n ≤ e3Nat n := by
  haveI : NeZero n := ⟨by omega⟩
  unfold e3Mod e3Nat
  apply csSup_le'
  rintro k ⟨S, hS, rfl⟩
  let φ : ZMod n → ℕ := fun x => (x - 1).val + 1
  have hφc : ∀ x, ((φ x : ℕ) : ZMod n) = x := by
    intro x
    simp only [φ, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    ring
  have hφinj : Function.Injective φ := by
    intro x y h
    have := congrArg (fun m : ℕ => (m : ZMod n)) h
    simpa [hφc] using this
  apply le_csSup (bdd_nat n)
  refine ⟨S.image φ, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    have := ZMod.val_lt (x - 1)
    simp only [Finset.mem_Icc, φ]
    omega
  · intro a ha b hb c hc hab hac hbc h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    have hxy : x ≠ y := fun e => hab (by rw [e])
    have hxz : x ≠ z := fun e => hac (by rw [e])
    have hyz : y ≠ z := fun e => hbc (by rw [e])
    apply hS x hx y hy z hz hxy hxz hyz
    have := congrArg (fun m : ℕ => (m : ZMod n)) h
    simpa [hφc] using this
  · exact Finset.card_image_of_injective _ hφinj

lemma part2 (n : ℕ) (hn : 1 ≤ n) : e3Nat n ≤ e3Mod (2 * n) := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  unfold e3Mod e3Nat
  apply csSup_le'
  rintro k ⟨S, hSub, hAP, rfl⟩
  apply le_csSup (bdd_mod (2 * n))
  let ψ : ℕ → ZMod (2 * n) := fun x => (x : ZMod (2 * n))
  have hinj : Set.InjOn ψ S := by
    intro x hx y hy h
    have hx' := Finset.mem_Icc.mp (hSub hx)
    have hy' := Finset.mem_Icc.mp (hSub hy)
    have := (ZMod.natCast_eq_natCast_iff' x y (2 * n)).mp h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact this
  refine ⟨S.image ψ, ?_, Finset.card_image_of_injOn hinj⟩
  intro a ha b hb c hc hab hac hbc h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  have hx' := Finset.mem_Icc.mp (hSub hx)
  have hy' := Finset.mem_Icc.mp (hSub hy)
  have hz' := Finset.mem_Icc.mp (hSub hz)
  have hxy : x ≠ y := fun e => hab (by rw [e])
  have hxz : x ≠ z := fun e => hac (by rw [e])
  have hyz : y ≠ z := fun e => hbc (by rw [e])
  have h1 : (((x : ℤ) + y - 2 * z : ℤ) : ZMod (2 * n)) = 0 := by
    simp only [ψ] at h
    push_cast
    rw [h]
    ring
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  have h3 : (x : ℤ) + y - 2 * z = 0 :=
    Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; push_cast; constructor <;> omega)
  exact hAP x hx y hy z hz hxy hxz hyz (by omega)

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_117877.main := by
  intro n hn
  exact ⟨ZetaAux.part1 n hn, ZetaAux.part2 n hn⟩
