module

public import PCoeff.Independent
public import PCoeff.WordSum

/-! # A site of the schedule and concatenated split words -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}


structure Site (α : Type) where
  letters : Type
  [fin : Fintype letters]
  R : Law letters
  len : ℕ
  pos : 0 < len
  word : letters → Word α len
  inj : Function.Injective word

attribute [instance] Site.fin

namespace Site
variable (D : ι → Site α)

abbrev Choices := ∀ i, (D i).letters
def laws (i : ι) := (D i).R

def depth : List ι → ℕ
  | [] => 0
  | i :: l => (D i).len + depth l

def run (x : Choices D) : ∀ l : List ι, Word α (depth D l)
  | [] => Fin.elim0
  | i :: l => Fin.append ((D i).word (x i)) (run x l)

theorem steps (l : List ι) : l.length ≤ depth D l := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.length_cons,depth]
    have := (D i).pos
    omega

theorem depth_add (l m : List ι) : depth D (l ++ m) = depth D l + depth D m := by
  induction l with
  | nil => simp [depth]
  | cons i l ih => simp [depth,ih,add_assoc]

theorem run_eq (x y : Choices D) (l : List ι) :
    run D x l = run D y l ↔ ∀ i ∈ l, x i = y i := by
  induction l with
  | nil => simp [run]; rfl
  | cons i l ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · intro h
      have hh : ((D i).word (x i),run D x l) = ((D i).word (y i),run D y l) :=
        (Fin.appendEquiv (α := α) _ _).injective h
      exact ⟨(D i).inj (congrArg Prod.fst hh),congrArg Prod.snd hh⟩
    rintro ⟨h,e⟩
    simp only [run,h,e]
    rfl

end Site

end Radial

end PMix.Fixed
