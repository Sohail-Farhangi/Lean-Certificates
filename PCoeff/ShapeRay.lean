module

public import PCoeff.ShapeShadow
public import PCoeff.EdgeJump

/-! # A coordinate ray cannot be synthesized from the other labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Shape
variable {s c : ℝ} {V U : List (Fin k)} {v : Fin k → ℝ}


theorem no_other (hp : p.Valid) (hs : Simple p) (ht : p.top = A ++ [w])
    (hx : ∀ j, 0 ≤ x j) (hn : 0 < ∑ j, x j)
    (hc : 0 < c) (he : height p x = c • height p (Pi.single w 1)) :
    0 < x w := by
  have hh := spanLen_full hp.1 (fun i ↦ (hp.2.2 i).1) x
  obtain ⟨i,_,hi,he'⟩ := anchor hp.1 hx (hn.trans_eq hh.symm)
  have hj := shadow hp ht hx hc he (he'.trans hh) hi
  have hh' : i = w := by
    apply hs
    intro y
    have h₀ : row p (Pi.single i 1 - Pi.single w 1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hj
    have ht' := Edge.roof_eq hp h₀ y
    simp only [dotProduct_single_one] at ht'
    exact ht'
  rwa [← hh']

theorem ray_top (hp : p.Valid) (hs : Simple p) (ht : p.top = A ++ [w])
    (hz : ∀ j, 0 < height p z j) (hx : ∀ j, 0 ≤ x j)
    (he : height p x = c • height p (Pi.single w 1)) :
    x = c • Pi.single w 1 := by
  let v := x - x w • Pi.single w 1
  have hv (i) : 0 ≤ v i := by
    by_cases hi : i = w
    · subst i; simp [v]
    simpa [v,hi] using hx i
  have he' : height p v = (c-x w) • height p (Pi.single w 1) := by
    change row p (x - x w • Pi.single w 1) = _
    rw [map_sub,map_smul,sub_smul]
    exact congrArg (· - x w • height p (Pi.single w 1)) he
  have hd : row p (v - (c-x w) • Pi.single w 1) = 0 := by
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr he'
  have h := Edge.roof_eq hp hd z
  rw [dotProduct_smul,smul_eq_mul,dotProduct_single_one] at h
  have h₀ : v = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hi' := (hv i).lt_of_ne (Ne.symm hi)
    have hsum := hi'.trans_le (Finset.single_le_sum (fun i _ ↦ hv i) (Finset.mem_univ i))
    have hl : 0 < height p z ⬝ᵥ v :=
      (mul_pos (hz i) hi').trans_le (Finset.single_le_sum
        (f:=fun j ↦ height p z j * v j) (fun j _ ↦ mul_nonneg (hz j).le (hv j))
        (Finset.mem_univ i))
    have hc := pos_of_mul_pos_left (hl.trans_eq h) (hz w).le
    have hn' := no_other hp hs ht hv hsum hc he'
    simp [v] at hn'
  rw [h₀,dotProduct_zero] at h
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right (hz _).ne')
  rw [hc]
  exact sub_eq_zero.mp h₀

end Shape

end Prism
end PMix.Fixed
