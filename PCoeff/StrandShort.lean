module

public import PCoeff.StrandReduce
public import PCoeff.FlowDominant

/-! # The primitive column passes the same return-time test -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

open Return
variable {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem time_le (h : Walk p l q) (hp : p.Valid) (hm : multiple q (undo l v) w)
    (hz : z ∈ cone p) : height p z ⬝ᵥ pole l w ≤ height p z ⬝ᵥ v := by
  obtain ⟨c,hc,hv⟩ := column h hp hm
  have ha : 0 ≤ height p z ⬝ᵥ pole l w := by
    rw [pole,transport_area h hp,dotProduct_single,mul_one]
    exact height_nn (undo_cone h hp hz) _
  rw [(measured hp hv z z).2]
  exact le_mul_of_one_le_left ha hc

theorem short (D : Cut p E J) (hs : Standard p) (h : Walk p l q)
    (hm : multiple q (undo l v) w) (hv : Short H v) : Short H (pole l w) := by
  intro z hz i
  exact (time_le h hs.1 hm (source_base D hs hz).1).trans_lt (hv _ hz i)

end Strand

end Hinge

end Prism
end PMix.Fixed
