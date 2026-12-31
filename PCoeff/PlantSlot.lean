module

public import PCoeff.PlantFree

/-! # From dummy choices to prescribed symbols -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}


structure Bundle (α : Type) where
  len : ℕ
  pos : 0 < len
  word : Word α len

def Bundle.site (w : Bundle α) : Site α where
  letters := Unit
  R := ⟨fun _ ↦ 1,fun _ ↦ zero_le_one,by simp⟩
  len := w.len
  pos := w.pos
  word := fun _ ↦ w.word
  inj := Function.injective_of_subsingleton _

variable (F : Free G p ι)

def slot : Option (Bundle α) → Site α
  | none => F.site
  | some w => w.site

def assign : ∀ s : Option (Bundle α), ι → (slot F s).letters
  | none, x => x
  | some _, _ => ()

theorem distribute (s : Option (Bundle α)) (a : (slot F s).letters) :
    (∑ i : ι, if assign F s i = a then F.P.free i else 0) = (slot F s).R.w a := by
  cases s with
  | none =>
    change ι at a
    change (∑ i : ι, if i = a then F.P.free i else 0) = F.P.free a
    simp
  | some w =>
    have h (i : ι) : assign F (some w) i = a := by cases a; rfl
    simp only [h, ite_true]
    exact F.P.total

def debit (G : Gauge α) (p : ℝ) : Option (Bundle α) → ℝ
  | none => 0
  | some w => p * G.roof w.len w.word

end Plant


end Radial

end PMix.Fixed
