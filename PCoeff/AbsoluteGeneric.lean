module

public import PCoeff.AbsoluteFailure
public import PCoeff.TourForce

/-! # Forcing a whole return region away from incomplete supports -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}


def Generic (p : Rows (Fin k)) (x : Fin k → ℝ) :=
  ∀ s, x ∈ represented p s → Complete p s

theorem generic_after {a b : Fin k} {A B : List (Fin k)}
    (h : Order.Axis p a b A B) (hl : Walk p l p) :
    ∃ v, Walk p v p ∧ ∀ x : Fin k → ℝ, (∀ i, 0 < x i) →
      Generic p (product ℝ (l++v) *ᵥ x) := by
  classical
  choose F hF using obstruction p
  let S := (Finset.univ.image F).erase 0
  obtain ⟨v,hv,ht⟩ := h.force_all S (fun _ h ↦ (mem_erase.mp h).1) hl
  refine ⟨v,hv,fun x hx s hs ↦ ?_⟩
  by_contra hn
  exact ht (F s) (mem_erase.mpr ⟨(hF s hn).1,Finset.mem_image_of_mem F (Finset.mem_univ _)⟩)
    x hx ((hF s hn).2 _ hs)

end Absolute

end PMix.Fixed
