import Target
import Mathlib.Data.Nat.Factorization.PrimePow

namespace WongPredecessors

theorem radical_factors (n : ℕ) : (wongRadical n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

theorem radical_le (n : ℕ) (hn : 0 < n) : wongRadical n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem term_positive (k : ℕ) : 0 < wongTerm k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [wongTerm]
    split
    · omega
    · exact Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) ih

theorem late_hit_iff_factors {k m : ℕ} (hm : Squarefree m) (hlate : m ≤ k + 2) :
    wongTerm (k + 1) = m ↔
      m < wongTerm k ∧ (wongTerm k).primeFactors = m.primeFactors := by
  constructor
  · intro hh
    rw [wongTerm] at hh
    split at hh
    · have := term_positive k
      omega
    · rename_i hns
      refine ⟨lt_of_le_of_ne ?_ ?_, ?_⟩
      · rw [← hh]
        exact radical_le _ (term_positive k)
      · intro he
        apply hns
        rwa [← he]
      · rw [← hh, radical_factors]
  · rintro ⟨hgt, hf⟩
    have he : wongRadical (wongTerm k) = m := by
      unfold wongRadical
      rw [hf]
      exact Nat.prod_primeFactors_of_squarefree hm
    have hns : ¬ Squarefree (wongTerm k) := by
      intro hs
      have : wongRadical (wongTerm k) = wongTerm k :=
        Nat.prod_primeFactors_of_squarefree hs
      omega
    rw [wongTerm, ite_eq_right hns, he]

theorem late_hit_iff_smooth_multiple {k m : ℕ} (hm : Squarefree m) (hlate : m ≤ k + 2) :
    wongTerm (k + 1) = m ↔
      ∃ d : ℕ, 2 ≤ d ∧ wongTerm k = m * d ∧ d.primeFactors ⊆ m.primeFactors := by
  have hm0 := hm.ne_zero
  have hk := term_positive k
  rw [late_hit_iff_factors hm hlate]
  constructor
  · rintro ⟨hgt, hf⟩
    have hd : m ∣ wongTerm k := by
      rw [← Nat.prod_primeFactors_of_squarefree hm]
      exact (Nat.prod_primeFactors_dvd_iff hk.ne').mpr (by rw [hf])
    obtain ⟨d, hd⟩ := hd
    have hd2 : 2 ≤ d := by
      by_contra h
      have hz : d = 0 ∨ d = 1 := by omega
      rcases hz with rfl | rfl <;> simp_all
    have hd0 : d ≠ 0 := by omega
    refine ⟨d, hd2, hd, ?_⟩
    rw [hd, Nat.primeFactors_mul hm0 hd0] at hf
    intro p hp
    rw [← hf]
    exact Finset.mem_union_right _ hp
  · rintro ⟨d, hd2, he, hsub⟩
    have hd0 : d ≠ 0 := by omega
    have hlt : m < m * d := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) (Nat.pos_of_ne_zero hm0)
    rw [he, Nat.primeFactors_mul hm0 hd0, Finset.union_eq_left.mpr hsub]
    exact ⟨hlt, rfl⟩

theorem late_prime_hit_iff_power {k p : ℕ} (hp : p.Prime) (hlate : p ≤ k + 2) :
    wongTerm (k + 1) = p ↔ ∃ e : ℕ, 2 ≤ e ∧ wongTerm k = p ^ e := by
  rw [late_hit_iff_factors hp.squarefree hlate, hp.primeFactors]
  constructor
  · rintro ⟨hgt, hf⟩
    have hpow : IsPrimePow (wongTerm k) :=
      isPrimePow_iff_card_primeFactors_eq_one.mpr (by simp [hf])
    obtain ⟨q, e, hq, he, heq⟩ := (isPrimePow_nat_iff (wongTerm k)).mp hpow
    have hqp : q = p := by
      rw [← heq, Nat.primeFactors_pow q he.ne', hq.primeFactors] at hf
      simpa using hf
    subst q
    refine ⟨e, ?_, heq.symm⟩
    by_contra hn
    have : e = 1 := by omega
    simp_all
  · rintro ⟨e, he, hpow⟩
    have hgt : p < p ^ e := by
      calc
        p = p ^ 1 := by simp
        _ < p ^ e := (pow_right_strictMono₀ hp.one_lt) (by omega)
    exact ⟨hpow ▸ hgt, by rw [hpow, Nat.primeFactors_pow p (by omega), hp.primeFactors]⟩

theorem minFac_mul_le_of_late_hit {k m : ℕ} (hm : Squarefree m) (hlate : m ≤ k + 2)
    (hhit : wongTerm (k + 1) = m) : m * m.minFac ≤ wongTerm k := by
  obtain ⟨d, hd, he, hsub⟩ := (late_hit_iff_smooth_multiple hm hlate).mp hhit
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hmem : d.minFac ∈ d.primeFactors :=
    hp.mem_primeFactors (Nat.minFac_dvd d) (by omega)
  have hmin := Nat.minFac_le_of_dvd hp.two_le (Nat.dvd_of_mem_primeFactors (hsub hmem))
  rw [he]
  exact Nat.mul_le_mul_left m (hmin.trans (Nat.minFac_le (by omega)))

theorem exclusion_interval_of_linear_bound {m k B : ℕ}
    (hm : Squarefree m) (hlate : m ≤ k + 2)
    (hbound : wongTerm k ≤ B * (k + 1)) (hgap : B * (k + 1) < m * m.minFac) :
    wongTerm (k + 1) ≠ m := by
  intro hhit
  exact (not_le_of_gt hgap) ((minFac_mul_le_of_late_hit hm hlate hhit).trans hbound)

#print axioms late_hit_iff_factors
#print axioms late_hit_iff_smooth_multiple
#print axioms late_prime_hit_iff_power
#print axioms minFac_mul_le_of_late_hit
#print axioms exclusion_interval_of_linear_bound

end WongPredecessors
