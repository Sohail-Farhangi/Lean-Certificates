module
public import Revision.YRModulus
public import Revision.YRConstant
public import Revision.YRSeparate
public import Revision.YRTest
public import Revision.YBOnce

/-! One polynomial: finite-cycle tests alone imply unbounded recurrence inside the set of Section 21, even without an integral root. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

open _root_.Katznelson.Lifting.Averaging.Positive Hull Drive

theorem single (h : Moments J) (hs : Stable J) {F : List Poly} (hr : JointRoot F)
    {p : Poly} (hp : p ∈ F) {A : Set Z.Y} (ha : Z.Pos A) :
    ∃ n : ℤ, ∃ x ∈ A, Z.R (p.eval n) x ∈ A := by
  by_cases he : p.natDegree = 0
  · obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero ha.2.ne'
    exact ⟨0,x,hx,by rw [const_zero hr hp he,eval_zero,Z.zero]; exact hx⟩
  by_contra! hn
  apply pos_per ha
  apply test J
  rintro g ⟨d,hd,hg⟩
  obtain ⟨a,hh⟩ := multiple hr hd
  refine ⟨along d a p,copies h ?_,avoid h ha ?_,fun u hu =>
    separate h hs (by rw [along_deg hd]; exact he) hu _⟩
  · intro n
    obtain ⟨i,hi⟩ := hh p hp n
    rw [hi,hg,eval_zero,(power Z).zero]
  intro n x hx
  rw [along_eval]
  exact hn _ _ hx

theorem singleton {p : Poly} (hr : JointRoot [p]) : Hit [p] := by
  intro Y _ _ _ T ht _ U ho hn
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have : Nonempty Y := hn.to_subtype.map Subtype.val
  obtain ⟨μ,he⟩ := T.ergodic_exists
  obtain ⟨J,h,hs⟩ := stable_law (measured he.1)
  obtain ⟨n,x,hx,hw⟩ := single h hs hr (p:=p) (by simp) (positive_open ht he.1 ho hn)
  exact ⟨n,x,hx,by simpa only [List.forall_mem_singleton] using hw⟩

theorem one_iff {X : Set ZeroCase.Ω} (C : ZeroCase.Record X) (p : Poly) :
    Works C.S [p] ↔ JointRoot [p] :=
  ⟨necessary,fun h => (works_iff_hit C _).mpr (singleton h)⟩


end Katznelson.Lifting.Averaging.RationalPart
end
