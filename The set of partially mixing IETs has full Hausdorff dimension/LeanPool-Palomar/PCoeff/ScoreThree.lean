module

public import PCoeff.ScoreSlots

/-! # A three-class subsystem in every nonflat channel -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence


structure Separated (I : Marks p) (a b c : Fin k) : Prop where
  one : a ≠ I.b
  two : b ≠ I.b
  three : c ≠ I.b
  ab : keyRow p I.a I.b a ≠ keyRow p I.a I.b b
  ac : keyRow p I.a I.b a ≠ keyRow p I.a I.b c
  bc : keyRow p I.a I.b b ≠ keyRow p I.a I.b c

theorem Separated.swap {a b c : Fin k} (h : Separated I a b c) :
    Separated I b a c := ⟨h.two,h.one,h.three,h.ab.symm,h.bc,h.ac⟩

theorem separated (he : I.A ≠ I.B) : ∃ i j, Separated I I.a i j := by
  obtain ⟨i,hi,j,hj,hf⟩ := I.axis.inner_pair he
  refine ⟨i,j,I.axis.2.1,(I.axis.mid hi).2,(I.axis.mid hj).2,?_,?_,?_⟩
  · intro h
    have hh := congrFun h (atom j)
    rw [first_probe I.axis hj,small_probe I.axis hj hi,flip_form I.axis.1 i j] at hh
    exact hf (by linarith)
  · intro h
    have hh := congrFun h (atom i)
    rw [first_probe I.axis hi,small_probe I.axis hi hj] at hh
    exact hf (by linarith)
  · intro h
    have hh := congrFun h (atom i)
    rw [small_probe I.axis hi hi,small_probe I.axis hi hj,self_form I.axis.1] at hh
    exact hf (by linarith)

end Bridge

end Mosaic

end PMix.Fixed
