module

public import PCoeff.Tape
public import PCoeff.SplitCharts

/-! # The bilateral future and its width coordinate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}


def future (C : Cut r A J) (ξ : Tape.Path (Gaps r A J)) (s : ℤ) :=
  C.br.code (fun i ↦ ξ (s+i))

theorem future_base (ξ : Tape.Path (Gaps r A J)) (s : ℤ) :
    future C ξ s ∈ slice J := C.br.code_mem_base _

theorem front_rate : ∃ D b : ℝ, 0 < D ∧ 0 < b ∧ C.br.Shrinks D b := by
  obtain ⟨δ,c,_,H⟩ := C.constants
  exact ⟨_,_,mul_pos (inv_pos.mpr H.floor) (inv_pos.mpr H.floor),
    neg_pos.mpr (log_neg (sub_pos.mpr H.lt) (sub_lt_self _ H.pos)),fun w _ ↦ H.diam w⟩

theorem future_step (ξ : Tape.Path (Gaps r A J)) (s : ℤ) :
    project (returnMatrix (ξ s)) (future C ξ (s+1)) = future C ξ s := by
  obtain ⟨_,_,hD,hb,h⟩ := front_rate C
  unfold future
  rw [C.br.code_step h hD hb (fun i ↦ ξ (s+i))]
  have he : (fun i : ℕ ↦ ξ (s+((i+1:ℕ):ℤ))) = fun i : ℕ ↦ ξ (s+1+i) := by
    funext i; congr 1; omega
  rw [he,Nat.cast_zero,add_zero]
  rfl

end Return

end PMix.Fixed
