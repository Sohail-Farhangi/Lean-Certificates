module
public import Revision.XUAction

/-! An isometric system on an orbit closure. No separability assumption on the ambient metric space. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

variable {Y : Type} [MetricSpace Y] (T : System Y) (y : Y)

def orbit := closure (Set.range fun n => T n y)

theorem maps (n : ℤ) : Set.MapsTo (T n) (orbit T y) (orbit T y) := by
  apply Set.MapsTo.closure _ (T.cont n)
  rintro _ ⟨m,rfl⟩
  exact ⟨n+m,T.add _ _ _⟩

def restrict : System (orbit T y) where
  run n x := ⟨T n x.val,maps T y n x.property⟩
  zero _ := Subtype.ext (T.zero _)
  add _ _ _ := Subtype.ext (T.add _ _ _)
  cont n := ((T.cont n).comp continuous_subtype_val).subtype_mk _

theorem orbit_distal (hi : ∀ n, Isometry (T n)) : Drive.Distal (restrict T y) := by
  intro x z w he
  have h : closure (Set.range fun n => (restrict T y n x,restrict T y n z)) ⊆
      {a : (orbit T y) × (orbit T y) | dist a.1 a.2 = dist x z} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)
    rintro _ ⟨n,rfl⟩
    exact (hi n).dist_eq x.val z.val
  have h' : dist w w = dist x z := h he
  exact dist_eq_zero.mp (h'.symm.trans (dist_self w))


end Katznelson.ZeroCase.Sections
end
