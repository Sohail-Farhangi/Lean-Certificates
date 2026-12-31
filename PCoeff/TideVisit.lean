module

public import PCoeff.TidePairs

/-! # A broad visit falls inside the controlled flag tube -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem visit (D : Port p E J q) (hp : p.Valid) (hk : 2 ≤ k) (hr : 0 < R)
    (ht : x ∈ raw (marked E J D.gap.val)) (hw : Widths D.start x y)
    (hz : z ∈ cone p) (hb : ∀ i, height p z i ≤ K) (hK : 0 ≤ K)
    (hm : MarginPairs y |s| R) (hg : rim p x f s ≤ |s|)
    (hd : K * volumeLoss p x f s ≤ u * (height p z ⬝ᵥ x)) (o : Fin k) :
    (x,z) ∈ dew p E J o (2*R) u := by
  have h := D.left
  have hh (i j) (hij : i ≠ j) := pair_rows h hp hw (z:=undo D.start z) (by rwa [cancel h])
    (by rwa [cancel h]) hK hg hij
  have he : undo D.start x = y := by rw [(h.width_iff.mp hw).2,cancel' h]
  have ht' : height p z ⬝ᵥ x = height q (undo D.start z) ⬝ᵥ y := by
    rw [(h.width_iff.mp hw).2,transport_area h hp]
  refine mem_iUnion.mpr ⟨⟨q,D.start,h⟩,mem_iUnion.mpr ⟨D,ht,?_⟩⟩
  rw [Dock.shift,he]
  have hy := (h.width_iff.mp hw).1
  refine ⟨fun i ↦ ⟨hm.ratio hy hk hr o i,hm.ratio hy hk hr i o⟩,?_⟩
  intro i j hij
  change duel q i j (undo D.start z) * y o ≤ (2*R)*u*(height q (undo D.start z) ⬝ᵥ y)
  have hv := undo_cone h hp hz
  have hh' : 0 ≤ duel q i j (undo D.start z) := add_nonneg
    (le_min (hv.1 i) (hv.1 j)) (le_min (hv.2 i) (hv.2 j))
  refine (mul_le_mul_of_nonneg_left (hm i j hij o) hh').trans ?_
  rw [mul_left_comm,← ht',duel,add_mul]
  have h₀ := hh i j hij
  refine (mul_le_mul_of_nonneg_left (add_le_add (h₀.1.trans hd) (h₀.2.trans hd)) hr.le).trans_eq ?_
  ring

end Tide
end RankBand
end PMix.Fixed
