module

public import PCoeff.CutSparse
public import PCoeff.FogEnd

/-! # A bounded-width visit forces membership in the small tube -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem tube_visit (D : Port p E J q) (hp : p.Valid)
    (ht : x ∈ raw (marked E J D.gap.val)) (hw : Widths D.start x y)
    (hz : z ∈ cone p) (hs : s ≠ 0) (ha : ∀ i, |s| ≤ y i)
    (hr : 0 < R) (hb : ∀ i, y i ≤ R*|s|)
    (hg : rim p x f s ≤ |s|)
    (hd : height p z ⬝ᵥ x - value p x z f s ≤ u * (height p z ⬝ᵥ x)) (o : Fin k) :
    (x,z) ∈ dew p E J o (2*R) u := by
  have h := D.left
  have hh := sparse h hp hw (z:=undo D.start z) (by rwa [cancel h]) hs ha
    (f:=undo D.start f) (by rwa [cancel h]) (u:=u * (height p z ⬝ᵥ x))
    (by rwa [cancel h,cancel h])
  have he : undo D.start x = y := by rw [(h.width_iff.mp hw).2,cancel' h]
  have ht' : height p z ⬝ᵥ x = height q (undo D.start z) ⬝ᵥ y := by
    rw [(h.width_iff.mp hw).2,transport_area h hp]
  refine mem_iUnion.mpr ⟨⟨q,D.start,h⟩,mem_iUnion.mpr ⟨D,ht,?_⟩⟩
  rw [Dock.shift,he]
  have hy := (h.width_iff.mp hw).1
  constructor
  · intro i
    have hw' (i j) : y i ≤ 2 * R * y j :=
      (hb i).trans ((mul_le_mul_of_nonneg_left (ha j) hr.le).trans
        (mul_le_mul_of_nonneg_right (by linarith : R ≤ 2*R) (hy j).le))
    exact ⟨hw' o i,hw' i o⟩
  intro i j hij
  change duel q i j (undo D.start z) * y o ≤ (2*R)*u*(height q (undo D.start z) ⬝ᵥ y)
  have hm := undo_cone h hp hz
  have hh' : 0 ≤ duel q i j (undo D.start z) := add_nonneg
    (le_min (hm.1 i) (hm.1 j)) (le_min (hm.2 i) (hm.2 j))
  refine (mul_le_mul_of_nonneg_left (hb o) hh').trans ?_
  rw [mul_left_comm,← ht']
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ (abs_pos.mpr hs)).mp (hh i j hij)) hr.le).trans_eq ?_
  ring

end RankBand

end PMix.Fixed
