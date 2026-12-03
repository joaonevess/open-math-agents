import OMAStatements.S_mo_275278

theorem OMA.solution : type_of% @OMA.S_mo_275278.main := by
  have key : ∀ n : ℕ, n < 562 →
    (Nat.Coprime n (Nat.totient n) ∧ n.primeFactors.card = 3 ↔
      n = 255 ∨ n = 345 ∨ n = 435 ∨ n = 455 ∨ n = 561) := by decide +kernel
  intro n hn
  exact key n (by omega)
