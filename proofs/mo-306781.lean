import OMAStatements.S_mo_306781

namespace ZetaAux
open OMA.S_mo_306781

def grayMasks : ℕ → ℕ → List ℕ
  | 0, 0 => [0]
  | 0, _ + 1 => []
  | _ + 1, 0 => [0]
  | n + 1, k + 1 => grayMasks n (k + 1) ++ ((grayMasks n k).reverse.map (· + 2 ^ n))

def mk (n : ℕ) (masks : List ℕ) : List (Finset (Fin n)) :=
  masks.map fun m => Finset.univ.filter fun i : Fin n => m.testBit i.1

instance (n k : ℕ) (l : List (Finset (Fin n))) : Decidable (IsGrayCode n k l) := by
  unfold IsGrayCode; infer_instance

theorem allGray : ∀ n ≤ 8, ∀ k ≤ n, IsGrayCode n k (mk n (grayMasks n k)) := by
  decide +kernel

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_306781.main := by
  intro n hn k hk
  exact ⟨_, ZetaAux.allGray n hn k hk⟩
