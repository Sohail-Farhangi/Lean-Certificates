module
public import Revision.YBHit
public import Revision.YDMean

/-! In a distal tower a qualitative return always contributes positive density. The support-transfer result then places a return in the constructed set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive

theorem near_of_hit {F : List Poly} (h : Hit F) : Near F := by
  intro Y _ _ _ _ _ T μ he ht hd J hm U ho hn
  obtain ⟨b,hb⟩ := hit_pos h he ht hd ho hn
  obtain ⟨L,δ,hδ,hh⟩ := many (FinitePattern.strong (based_of_distal hd ht he)) hb
  have hp := FinitePattern.mean (fun _ => measureReal_nonneg) hδ hh
    (box_law (positive_open ht he.1 ho hn) hm F)
  exact pos_iff_ne_zero.mpr fun h0 => hp.ne' (by rw [Measure.real,h0,ENNReal.toReal_zero])

theorem works_iff_hit {X : Set ZeroCase.Ω} (C : ZeroCase.Record X) (F : List Poly) :
    Works C.S F ↔ Hit F := by
  refine ⟨?_,fun h => of_near C (near_of_hit h)⟩
  intro hw Y _ _ _ T ht hd U ho hn
  obtain ⟨n,_,_,hh⟩ := hw T ht hd U ho hn 0
  exact ⟨n,hh⟩


end Katznelson.Lifting.Averaging.Positive
end
