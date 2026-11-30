import OMAReductions.R_Erdos727_erdos_727_R1_H4_R2

namespace A7E727

lemma key (m p : ℕ) :
    (m+1).factorization p + (m+1).centralBinom.factorization p =
      (2*(2*m+1)).factorization p + m.centralBinom.factorization p := by
  have h := Nat.succ_mul_centralBinom_succ m
  have h1 : (m+1) ≠ 0 := by omega
  have h2 : (m+1).centralBinom ≠ 0 := (Nat.centralBinom_pos _).ne'
  have h3 : 2*(2*m+1) ≠ 0 := by omega
  have h4 : m.centralBinom ≠ 0 := (Nat.centralBinom_pos _).ne'
  have := congrArg (fun x => x.factorization p) h
  simp only [Nat.factorization_mul h1 h2, Nat.factorization_mul h3 h4, Finsupp.add_apply] at this
  exact this

lemma not_dvd_odd {n i j p : ℕ} (hp : p.Prime) (hj : j < i) (hip : 2*i < p) (hd : p ∣ n+i) :
    (2*(2*(n+j)+1)).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have hp2 : ¬ p ∣ 2 := by
    intro h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have h' : p ∣ 2*(n+j)+1 := (hp.dvd_mul.mp h).resolve_left hp2
  have h3 : p ∣ 2*(n+i) := dvd_mul_of_dvd_right hd 2
  obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - j - 1, by omega⟩
  have heq : 2*(n+(j+1+d)) = (2*(n+j)+1) + (2*d+1) := by ring
  rw [heq] at h3
  have h4 : p ∣ 2*d+1 := (Nat.dvd_add_right h').mp h3
  have := Nat.le_of_dvd (by omega) h4
  omega

end A7E727

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 := by
  intro n i p hp hi hip hd
  have stable : ∀ j, j < i →
      (n+j).centralBinom.factorization p = n.centralBinom.factorization p := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hk := A7E727.key (n+j) p
      have h0 := A7E727.not_dvd_odd hp (by omega : j < i) hip hd
      have h1 : (n+j+1).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - j - 1, by omega⟩
        have e : n + (j+1+d) = (n+j+1) + d := by ring
        rw [e] at hd
        have h4 : p ∣ d := (Nat.dvd_add_right h).mp hd
        have h5 : 0 < d := by omega
        have := Nat.le_of_dvd h5 h4
        omega
      rw [← ih (by omega), show n + (j+1) = n+j+1 by ring]
      omega
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
  have hk := A7E727.key (n+j) p
  have h0 := A7E727.not_dvd_odd hp (by omega : j < j+1) hip hd
  have hs := stable j (by omega)
  rw [show n + (j+1) = n+j+1 by ring] at hd ⊢
  omega
