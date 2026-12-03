import OMAStatements.S_mo_162186
import Mathlib

namespace ZDnf
open OMA.S_mo_162186 RegularExpression

theorem nodes_clause : ∀ {n : ℕ} (c : Fin n → Bool), regexNodes (clauseRegex c) ≤ 4 * n + 1
  | 0, c => by simp [clauseRegex, regexNodes]
  | n + 1, c => by
    have ih := nodes_clause (fun i : Fin n => c i.succ)
    cases h : c 0 <;>
      simp [clauseRegex, regexNodes, symbolRegex, h] <;> omega

theorem nodes_dnf {n : ℕ} : ∀ cs : List (Fin n → Bool),
    regexNodes (dnfRegex cs) ≤ cs.length * (4 * n + 2) + 1
  | [] => by simp [dnfRegex, regexNodes]
  | c :: cs => by
    have h1 := nodes_clause c
    have h2 := nodes_dnf cs
    simp only [dnfRegex, regexNodes, List.length_cons]
    nlinarith

theorem sym_matches (r : Bool) (a : List Bool) :
    a ∈ (symbolRegex r).matches' ↔ ∃ s : Bool, a = [s] ∧ (r = true → s = true) := by
  cases r
  · simp [symbolRegex]
    rw [Language.mem_add]
    exact Iff.rfl
  · simp [symbolRegex]
    exact Iff.rfl

theorem clause_matches : ∀ {n : ℕ} (c : Fin n → Bool) (w : List Bool),
    w ∈ (clauseRegex c).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∀ i, c i = true → a i = true
  | 0, c, w => by
    simp only [clauseRegex, matches'_epsilon, Language.mem_one]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, by simp, fun i => i.elim0⟩
    · rintro ⟨a, rfl, _⟩
      simp
  | n + 1, c, w => by
    simp only [clauseRegex, matches'_mul, Language.mem_mul, sym_matches,
      clause_matches (fun i : Fin n => c i.succ)]
    constructor
    · rintro ⟨_, ⟨s, rfl, hs⟩, _, ⟨a', rfl, ha'⟩, rfl⟩
      refine ⟨Fin.cons s a', ?_, ?_⟩
      · rw [List.ofFn_succ]; simp
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hs
        · simpa using ha' j
    · rintro ⟨a, rfl, ha⟩
      refine ⟨_, ⟨a 0, rfl, ha 0⟩, _, ⟨fun i => a i.succ, rfl, fun i => ha i.succ⟩, ?_⟩
      rw [List.ofFn_succ]; rfl

theorem dnf_matches {n : ℕ} : ∀ (cs : List (Fin n → Bool)) (w : List Bool),
    w ∈ (dnfRegex cs).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∃ c ∈ cs, ∀ i, c i = true → a i = true
  | [], w => by simp [dnfRegex]
  | c :: cs, w => by
    simp only [dnfRegex, matches'_add, Language.mem_add, clause_matches, dnf_matches cs]
    constructor
    · rintro (⟨a, h1, h2⟩ | ⟨a, h1, c', hc', h2⟩)
      · exact ⟨a, h1, c, List.mem_cons_self, h2⟩
      · exact ⟨a, h1, c', List.mem_cons_of_mem _ hc', h2⟩
    · rintro ⟨a, h1, c', hc', h2⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact Or.inl ⟨a, h1, h2⟩
      · exact Or.inr ⟨a, h1, c', hc', h2⟩

end ZDnf

open OMA.S_mo_162186

theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  intro n clauses
  refine ⟨?_, fun word => ?_⟩
  · have := ZDnf.nodes_dnf clauses
    exact this
  · rw [ZDnf.dnf_matches]
    constructor
    · rintro ⟨a, h1, h2⟩
      exact ⟨a, ⟨h1, h2⟩, fun a' ⟨h1', _⟩ => List.ofFn_injective (h1'.symm.trans h1)⟩
    · rintro ⟨a, h, _⟩
      exact ⟨a, h⟩
