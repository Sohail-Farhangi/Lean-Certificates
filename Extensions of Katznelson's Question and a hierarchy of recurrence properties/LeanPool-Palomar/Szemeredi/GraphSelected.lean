module
public import Szemeredi.GraphLevel
public import Szemeredi.GraphLabel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # A full equivariant stationary label for the row extension -/
namespace Suffix
attribute [local instance] Ultrafilter.semigroup

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} (L : Level D μ a)

abbrev production (D : DiagramAt k d Y) (a : ℕ) := D.present (motion k d a 1)

structure Selected (D : DiagramAt k d Y) (a : ℕ) (p : Ultrafilter Gamma) where
  q : Ultrafilter (D.Times Gamma)
  ok : q ∈ (production D a).admissible p
  idem : q*q = q
  minimal : ∀ x : Hilb D.ref, ((production D a).kernel ok).op x = x ↔
    ∀ t, ∀ ht : t ∈ (production D a).admissible p, t*t = t →
      ((production D a).kernel ht).op x = x

theorem select (hp : p*p = p) (h : valid D p a 1) : Nonempty (Selected D a p) := by
  obtain ⟨q,hq,he,hm⟩ := Presentation.choose_minimum hp h
  exact ⟨q,hq,he,hm⟩

abbrev Alphabet (k : ℕ) := Axes k → Joining.Labels

def roll (g : Axes k) (z : Alphabet k) (h : Axes k) := z (h*g)

theorem roll_meas (g : Axes k) : Measurable (roll g) :=
  measurable_pi_iff.mpr fun h => measurable_pi_apply (h*g)

namespace Selected
variable (S : Selected D a p)

abbrev ref := (production D a).kernel S.ok

def label (z : Cell (Face d) Y) : Alphabet k :=
  fun h => S.ref.label (D.applyMaps (L.exterior.rep h) z)

theorem equivariant (g : Axes k) (z : Cell (Face d) Y) :
    S.label L (D.applyMaps (L.exterior.rep g) z) = roll g (S.label L z) := by
  funext h
  unfold roll label
  rw [map_mul]
  rfl

theorem factor (g : Axes k) :
    Measurable[S.ref.factor,S.ref.factor] (D.applyMaps (L.exterior.rep g)) :=
  (L.exterior.toPresentation 1 g).invariant S.ok S.minimal

theorem idempotent (x : Hilb D.ref) : S.ref.op (S.ref.op x) = S.ref.op x :=
  ((production D a).maps.proper D.href).idem (Presentation.admissible_iff.mp S.ok).2.2.1 S.idem x

theorem stationary : Measurable[S.ref.factor] (S.label L) := by
  have h (g : Axes k) : Measurable[S.ref.factor] (fun z => S.label L z g) :=
    (S.ref.label_meas S.idempotent).comp (S.factor L g)
  let : MeasurableSpace (Cell (Face d) Y) := S.ref.factor
  exact Measurable.of_eval h

theorem measurable : Measurable (S.label L) :=
  (S.stationary L).mono S.ref.factor_le le_rfl

theorem complete :
    Measurable[MeasurableSpace.comap (S.label L) inferInstance] S.ref.label := by
  have h : S.ref.label = (fun z => S.label L z 1) := by
    funext z
    unfold label
    rw [map_one]
    rfl
  rw [h]
  have hm : Measurable[MeasurableSpace.comap (S.label L) inferInstance] (S.label L) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply _).comp hm

end Selected
end Suffix
end Szemeredi.Graph
