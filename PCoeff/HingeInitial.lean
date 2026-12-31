module

public import PCoeff.HingeImprove
public import PCoeff.PrismNonflat

/-! # A solitary standard row supplies an initial suffix -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


theorem initial (hk : 4 ≤ k) (hs : Solitary r) (h : Axis r a b A B) : ∃ n, Offer r n := by
  induction A using List.reverseRecOn with
  | nil =>
    have he := h.perm.length_eq
    have hb : B = [] := List.length_eq_zero_iff.mp he.symm
    subst B
    exact ((hs r (reach_self r)).nonflat hk ⟨a,b,[],h⟩).elim
  | append_singleton L i _ =>
    have hi : i ∈ B := h.perm.mem_iff.mp (by simp)
    obtain ⟨M,N,rfl⟩ := List.append_of_mem hi
    cases N with
    | nil => exact (different hs (reach_self r) h).elim
    | cons j N => exact ⟨_,r,a,b,i,j,L,M,N,reach_self r,h,rfl⟩

end Hinge

end Prism
end PMix.Fixed
