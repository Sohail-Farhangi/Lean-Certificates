module
public import Katznelson.UniformHits

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Finset

variable {S : Set ℕ} {k T : ℕ} {ε : ℝ}

theorem one_coeff {a : ℝ} (ha : |a| ≤ 1) :
    complexity (SpecialGP.atom a 1 one_pos) ≤ 1 := by
  rw [complexity]
  exact max_le (Nat.ceil_le.mpr (by simpa using ha)) le_rfl

theorem multiple_of_short {d : ℕ} (hT : 0 < T)
    (h : integerDistance ((SpecialGP.atom (1/T) 1 one_pos).eval d) < 1/T) : T ∣ d := by
  have hp : 0 < (T : ℝ) := by positivity
  rw [SpecialGP.eval,pow_one,one_div,inv_mul_eq_div,integerDistance] at h
  let z := round ((d:ℝ)/T)
  have he : |(d:ℝ) - T*(z:ℝ)| < 1 := by
    rw [show (d:ℝ) - T*(z:ℝ) = ((d:ℝ)/T - z) * T by field_simp,abs_mul,abs_of_pos hp]
    exact (lt_div_iff₀ hp).mp (by rw [one_div]; exact h)
  have hh : |(d:ℤ) - T*z| < 1 := by exact_mod_cast he
  rw [abs_lt] at hh
  exact Int.natCast_dvd_natCast.mp ⟨z,by omega⟩

theorem HitsAt.multiples (hT : 0 < T)
    (h : HitsAt S (k+1) (min ε (1/T))) :
    HitsAt {d | d ∈ S ∧ T ∣ d} k ε := by
  intro m hm hmk P hP
  let A : SpecialGP := .atom (1/T) 1 one_pos
  let Q : Fin (m+1) → SpecialGP := Fin.cons A P
  have hQ : ∀ i, complexity (Q i) ≤ k+1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show Q 0 = A from Fin.cons_zero _ _]
      have hh : (1:ℝ) ≤ T := by exact_mod_cast hT
      apply (one_coeff _).trans (show 1 ≤ k+1 by omega)
      rw [abs_of_pos (by positivity)]
      exact div_le_self zero_le_one hh
    rw [show Q j.succ = P j from Fin.cons_succ _ _ _]
    exact (hP j).trans (Nat.le_succ _)
  obtain ⟨d,hd,hg⟩ := h (m+1) (by omega) (by omega) Q hQ
  refine ⟨d,⟨hd,multiple_of_short hT ?_⟩,fun i => ?_⟩
  · simpa [Q,A] using (hg 0).trans_le (min_le_right _ _)
  simpa [Q] using (hg i.succ).trans_le (min_le_left _ _)

end NilBohr.Alweiss
end
