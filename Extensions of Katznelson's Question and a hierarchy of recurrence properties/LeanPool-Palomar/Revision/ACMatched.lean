module
public import Revision.ACCorrelation
public import Revision.ACShelf

/-! Subtraction of a common pivot proves simultaneous comparison on the original window from the two inputs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree
open scoped ComplexConjugate
namespace Clock

variable {V : Times} {P : Process → Prop}

theorem reduced (hu : Uniform P) (hm : Modelled V P) : Reduces (Shelf hu hm) := by
  rintro F _ _ ⟨Z,hz,w,h,rfl⟩ q s _ a ha c hc
  let u := Word.both q a c w
  have h' := (Word.used h q ha hc).clean
  exact ⟨test hu hm Z hz (Word.clean u) (fun l hl => (h' l hl).2),
    ⟨Z,hz,Word.clean u,h',rfl⟩,Word.correlations w q a c⟩

variable {ι : Type} [Fintype ι] {Z : ι → Process}

theorem matched (hv : Windows V) (hu : Uniform P) (hm : Modelled V P)
    (hz : ∀ i, P (Z i)) (w : ∀ i, Word (Z i)) {L : ∀ i, Space (Z i)}
    (hl : ∀ i, Ordinary (w i).x (L i)) :
    Matched (fun i => (w i).x) L V := by
  let F := ⋃ i, Prod.fst '' {l | l ∈ w i}
  have hf : F.Finite := Set.finite_iUnion fun i => ((w i).finite_toSet).image _
  have hc (i : ι) : Word.Active F (Word.clean (w i)) := by
    apply Word.Uses.clean
    intro l hl'
    exact Set.mem_iUnion.mpr ⟨i,l,hl',rfl⟩
  let t (i : ι) := test hu hm _ (hz i) (Word.clean (w i)) (fun l h => (hc i l h).2)
  have h : Win t := simultaneous hv _ (reduced hu hm) (start hu hm) _ hf t
    (fun i => ⟨Z i,hz i,Word.clean (w i),hc i,rfl⟩)
  exact h.reads (fun i => Word.multiplier (w i)) (fun i => (hl i).tendsto)

end Clock

end Katznelson.Lifting.Averaging
end
