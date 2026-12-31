module

public import PCoeff.PacketCone
public import PCoeff.AngleBand
public import PCoeff.ThreadAvailable

/-! # Every realized finite prefix is visible from its open cone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}

open PMix.Window.Gate Real
variable {H : ℤ → Box S} {β : ℝ}

open PMix.Tree Deck
variable {ι η : Type} [Fintype ι] [Fintype η] {ρ : ℝ}
   (P : Pack (gauge S.cut S.margin) K ρ n ι η) {w : List (ι ⊕ η)}


theorem patch_clip (H : ℤ → Box S) (j : ℕ) :
    Radial.Plant.patch H 1 j =
      (clip H 1 j).flatMap (fun q ↦ List.ofFn q.word) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [clip_add,patch_add,patch_one,List.flatMap_append,ih]
    simp [clip,word]

theorem seen_prefix (he : clip H 1 j = w.map P.item) (ht : 0 < t) :
    t • point S.cut S.standard H 1 false ∈ Pack.cone (P.join w) := by
  let l := (Radial.Plant.patch H 1 j).length
  have hh : List.ofFn (part (unroll H) (seam H 1) l) = List.ofFn (P.join w) := by
    rw [P.join_list,← show Radial.Plant.patch H 1 j = P.unwrap w by
      rw [patch_clip,he,List.flatMap_map]; rfl]
    exact unroll_patch H 1 j
  have hi := (future_tile S.cut (unroll H) (seam H 1) l).1
  rw [spell,hh] at hi
  exact raw_smul hi ht

end Bridge

end Mosaic

end PMix.Fixed
