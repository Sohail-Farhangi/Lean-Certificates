module

public import PCoeff.AngleSize

/-! # Future test lists use only their prescribed finite prefix -/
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


open PMix.Tree
variable {H' : ℤ → Box S}
theorem clip_eq (he : clip H 1 j = clip H' 1 j) (hi : e < j) :
    Wings.future H e = Wings.future H' e := by
  have hg : clip H 1 (e+1) = clip H' 1 (e+1) := by
    rw [← clip_take H 1 hi,← clip_take H' 1 hi,he]
  rw [clip_add,clip_add] at hg
  have hh := (List.append_inj hg ((clip_len H 1 e).trans (clip_len H' 1 e).symm)).2
  have hk : H (1+e) = H' (1+e) := by simpa [clip,word] using hh
  exact congrArg (op S) hk

theorem path_eq (he : clip H 1 j = clip H' 1 j) (J : Finset ℕ) (B R : ℝ) :
    paths (Wings.future H) J B R j = paths (Wings.future H') J B R j := by
  suffices ∀ e ≤ j, paths (Wings.future H) J B R e = paths (Wings.future H') J B R e from
    this _ le_rfl
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [paths,paths,ih (by omega)]
    have hh : choices (Wings.future H) J B i = choices (Wings.future H') J B i := by
      funext z
      unfold PMix.Window.Gate.choices
      rw [clip_eq he (show i < j from hi)]
    rw [hh]

theorem tests_eq (he : clip H 1 j = clip H' 1 j) (c : ℝ) :
    tests W H c j = tests W H' c j := by
  have hh : branches (Wings.future H) W.test.test.B c j j =
      branches (Wings.future H') W.test.test.B c j j := by
    funext J
    exact path_eq he _ _ _
  rw [tests,tests,normals,normals,tips,tips,hh,Wings.prod,Wings.prod,he]

end Bridge

end Mosaic

end PMix.Fixed
