module

public import PCoeff.BarRemainder
public import PCoeff.EdgeOverlap

/-! # Obstruction to two adjacent successes across an isolated branch -/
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

variable {v : Fin k → ℝ}



def Isolated (p : Rows (Fin k)) (x : Fin k → ℝ) (w : Fin k) :=
  ∀ {U a b}, follows p x U a b → height p (vector U) = height p (Pi.single w 1) →
    a ∈ piece p.top x w

theorem terminal (hp : p.Valid) (hs : Simple p) (ht : p.top = A ++ [w] ∨ p.bottom = A ++ [w])
    (hz : ∀ m, 0 < height p z m) : Isolated p x w :=
  fun h ↦ remainder hp hs ht hz h

theorem together (hp : p.Valid) (hs : Isolated p x w)
    (hz : ∀ m, 0 < height p z m) (hx : ∀ i, 0 < x i)
    (h : Match p x v a b) (g : Match p x v (a+p.jump x w) (b+p.jump x w)) :
    a ∈ piece p.top x w ↔ b ∈ piece p.top x w := by
  obtain ⟨U,_,hu,hu'⟩ := h
  obtain ⟨V,_,hv,hv'⟩ := g
  have he := (roof_eq hp hu' z).trans (roof_eq hp hv' z).symm
  change cost (height p z) U = cost (height p z) V at he
  change row p (_ - _) = 0 at hu' hv'
  rw [map_sub,sub_eq_zero] at hu' hv'
  constructor
  · intro ha
    have hf : follows p x ([w]++V) a (b+p.jump x w) := by
      change follows p x (w::V) _ _
      rw [follows,hp.iet_apply hx ha]
      exact ⟨ha,hv⟩
    have hl : U.length ≤ ([w]++V).length := by
      by_contra! hn
      obtain ⟨W,hW,_⟩ := follow_prefix hp hx hf hu hn.le
      rw [hW,cost_add,cost_add,cost_one] at he
      linarith only [he,hz w,cost_nn hz W]
    obtain ⟨W,hW,hw⟩ := follow_prefix hp hx hu hf hl
    apply hs hw
    have he' := congrArg (fun L ↦ row p (vector L)) hW
    rw [append_vector,append_vector,map_add,map_add,hu',hv',vector_one,add_comm] at he'
    exact (add_left_cancel he').symm
  · intro hb
    have hf : follows p x (U++[w]) a (b+p.jump x w) := by
      apply follow_add hu
      rw [follows,follows,hp.iet_apply hx hb]
      exact ⟨hb,rfl⟩
    have hl : V.length ≤ (U++[w]).length := by
      by_contra! hn
      obtain ⟨W,hW,_⟩ := suffix hp hx hf hv hn.le
      rw [hW,cost_add,cost_add,cost_one] at he
      linarith only [he,hz w,cost_nn hz W]
    obtain ⟨W,hW,hw⟩ := suffix hp hx hv hf hl
    apply hs hw
    have he' := congrArg (fun L ↦ row p (vector L)) hW
    rw [append_vector,append_vector,map_add,map_add,hu',hv',vector_one,add_comm] at he'
    exact (add_right_cancel he').symm

end Hinge

end Prism
end PMix.Fixed
