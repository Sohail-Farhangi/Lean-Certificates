module
public import Szemeredi.GraphSuffix
public import Szemeredi.GraphSeed
public import Szemeredi.GraphRealize

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The induction invariant on a suffix of the physical axes -/

namespace Suffix

variable {Y : Type} [MeasurableSpace Y] {k d : ℕ}

abbrev DiagramAt (k d : ℕ) (Y : Type) [MeasurableSpace Y] :=
  Diagram (Face d) Y (Fin d) (ShiftSpace k)

structure Exterior (D : DiagramAt k d Y) (a : ℕ) where
  rep : Axes k →* D.Maps
  ref : ∀ h, MeasurePreserving (D.applyMaps (rep h)) (D.ref : Measure _) (D.ref : Measure _)
  wit : ∀ h, MeasurePreserving (D.applyMaps (rep h)) (D.wit : Measure _) (D.wit : Measure _)
  equiv : ∀ h i, ∀ᵐ y ∂(D.marg (D.face i) : Measure Y),
    D.row i (rep h (D.face i) y) = outside k a h (D.row i y)

variable {D : DiagramAt k d Y} {a b : ℕ}

def Exterior.symmetry (E : Exterior D a) (h : Axes k) : D.Symmetry (outside k a h) :=
  ⟨E.rep h,E.ref h,E.wit h,E.equiv h⟩

def Exterior.prep (E : Exterior D (a+1)) (g : Gamma) : D.Symmetry (symShift (axis k a g)) := by
  have h : outside k (a+1) (axis k a g) = symShift (axis k a g) := by
    unfold outside
    rw [inserted]
  exact h ▸ E.symmetry (axis k a g)

def Exterior.trim (E : Exterior D (a+1)) : Exterior D a where
  rep := E.rep.comp (cut k a)
  ref h := E.ref _
  wit h := E.wit _
  equiv h i := by
    have ht := E.equiv (cut k a h) i
    simp only [outside,truncate] at ht
    exact ht

def Exterior.toPresentation (E : Exterior D a) (b : ℕ) (h : Axes k) :
    (D.present (motion k d a b)).Exterior :=
  Diagram.Symmetry.exterior D _ (E.symmetry h) (E.rep h⁻¹)
    (show E.rep h⁻¹ * E.rep h = 1 by rw [← map_mul,inv_mul_cancel,map_one])
    (continuous_symShift _).measurable (fun i g x => interchangeable a b i g h x)

structure Level (D : DiagramAt k d Y) (μ : ProbabilityMeasure (ShiftSpace k)) (a : ℕ) where
  geometry : D.face = opposite
  hierarchy : Hierarchy D.ref D.wit
  diagonal : D.Diagonal μ
  exterior : Exterior D a

variable {μ : ProbabilityMeasure (ShiftSpace k)} {p : Ultrafilter Gamma}

def valid (D : DiagramAt k d Y) (p : Ultrafilter Gamma) (a b : ℕ) :=
  ((D.present (motion k d a b)).admissible p).Nonempty

def Level.trim (H : Level D μ (a+1)) : Level D μ a :=
  ⟨H.geometry,H.hierarchy,H.diagonal,H.exterior.trim⟩

theorem Level.prepend (H : Level D μ (a+1)) (h : valid D p (a+1) 0) :
    valid D p a 1 := by
  obtain ⟨q,hq⟩ := h
  exact ⟨_,Diagram.admissible_prepend (V := motion k d (a+1) 0) (W := motion k d a 1)
    H.exterior.prep (switch a) hq⟩

end Suffix
end Szemeredi.Graph
