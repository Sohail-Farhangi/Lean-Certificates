module
public import Szemeredi.GraphRegion
public import Szemeredi.GraphDraw
public import Szemeredi.MomentsSelected

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

namespace Suffix

open Replicas

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {α β : ProbabilityMeasure (space d Y)}
    (L : Level D μ a) (S : Selected D a p)

/-! # The actual stationary trace in a suffix extension -/

structure Entry (L : Level D μ a) (S : Selected D a p) (α β : ProbabilityMeasure (space d Y)) where
  grid : Moments.Grid.GridLaw D.ref D.wit α β
  trace : Cell (Face d) Y → Alphabet k
  conclusion : Moments.Grid.Entry (limit S.q ((production D a).maps.motion.graph D.wit))
    D.ref D.wit α β (S.label L) trace
  equiv : ∀ g, ∀ᵐ w ∂(D.wit : Measure _), trace (D.applyMaps (L.exterior.rep g) w) = roll g (trace w)
  sample : Rejoin.Sample (D.wit : Measure (Cell (Face d) Y)) trace L.diagonal.x

theorem make_entry (hd : 0 < d)
    (H : Moments.Grid.GridLaw D.ref D.wit α β) : Nonempty (Entry L S α β) := by
  cases d with
  | zero => exact (Nat.not_lt_zero _ hd).elim
  | succ n =>
    obtain ⟨f,hf,he⟩ := S.witness_entry L H
    obtain ⟨R⟩ := Rejoin.sample_exists (τ := (D.wit : Measure (Cell (Face _) Y)))
      hf.meas L.diagonal.mp.measurable
    exact ⟨⟨H,f,hf,he,R⟩⟩

def rollIso (g : Axes k) : Alphabet k ≃ᵐ Alphabet k where
  toFun := roll g
  invFun := roll g⁻¹
  left_inv y := by ext; simp [roll]
  right_inv y := by ext; simp [roll]
  measurable_toFun := roll_meas _
  measurable_invFun := roll_meas _

omit [StandardBorelSpace Y] [Nonempty Y] [TopologicalSpace Y] [BorelSpace Y]
    [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y] in
theorem row_equiv (g : Axes k) (i : Fin d) :
    ∀ᵐ z ∂(D.ref : Measure _), D.rows (D.applyMaps (L.exterior.rep g) z) i =
      outside k a g (D.rows z i) :=
  (D.href _).quasiMeasurePreserving.ae (L.exterior.equiv g i)

omit [StandardBorelSpace Y] [Nonempty Y] [TopologicalSpace Y] [BorelSpace Y]
    [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y] in
theorem common_equiv (g : Axes k) (i : Fin d) :
    ∀ᵐ z ∂(D.wit : Measure _), L.diagonal.x (D.applyMaps (L.exterior.rep g) z) =
      outside k a g (L.diagonal.x z) := by
  filter_upwards [L.diagonal.equal,(L.exterior.wit g).quasiMeasurePreserving.ae L.diagonal.equal,
    (D.hwit (D.face i)).quasiMeasurePreserving.ae (L.exterior.equiv g i)] with z hz ht he
  rw [← ht i,← hz i]
  exact he

namespace Entry
variable {L S} (R : Entry L S α β)

def originLabel (L : Level D μ a) (S : Selected D a p) := S.label L ∘ view 0

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem measurable_origin : Measurable (originLabel L S) :=
  (S.measurable L).comp (view_meas _)

include R in
theorem law : (D.wit : Measure _).map R.trace = (α : Measure _).map (originLabel L S) := by
  unfold originLabel
  rw [← Measure.map_map (S.measurable L) (view_meas _),(R.grid.reference 0).map_eq]
  exact R.conclusion.law

end Entry
end Suffix
end Szemeredi.Graph
