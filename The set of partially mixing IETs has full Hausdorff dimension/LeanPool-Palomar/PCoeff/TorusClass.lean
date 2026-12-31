module

public import PCoeff.TorusRealize

/-! # Common rotation coefficients imply agreement in absolute homology -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Torus
open PMix.Rauzy PMix.Fixed.Order Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {a b i : Fin k} {A : List (Fin k)}
  {x y z v : Fin k → ℝ} {r s t : ℝ} {u w : List (Fin k)}


theorem annihilate (hp : p.Valid) (h : ∀ z : Fin k → ℝ, p.jump z ⬝ᵥ v = 0) :
    height p v = 0 := by
  have he : form p *ᵥ v = 0 := by
    funext i
    have hh : height p (Pi.single i 1) ⬝ᵥ v = 0 := by rw [height_jump,neg_dotProduct,h,neg_zero]
    rw [← applied,← dotProduct_mulVec,single_dotProduct,one_mul] at hh
    exact hh
  rwa [← applied,← mulVec_transpose,skew hp,neg_mulVec,neg_eq_zero]

theorem Counts.eq (hp : p.Valid) (hu : Counts p a b A m n u) (hw : Counts p a b A m n w) :
    same p u w := by
  apply annihilate hp
  intro z
  rw [dotProduct_sub,hu z,hw z,sub_self]

def dictionary (k N : ℕ) := (bounded_words k N).toFinset

theorem mem_dict : w ∈ dictionary k N ↔ w.length ≤ N := Set.Finite.mem_toFinset _

end Torus

end PMix.Fixed
