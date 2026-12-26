module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-!
# Two-sided paths and invariant probabilities

A closed serial relation on a nonempty compact metrizable space
admits two-sided paths. The shift on the compact space of such
paths carries an invariant probability. A recorded finite edge
label can be included as a coordinate of the destination state.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

variable {X : Type*} (R : X → X → Prop)

def paths : Set (ℤ → X) := {z | ∀ i, R (z i) (z (i+1))}

abbrev Orbit := ↥(paths R)

namespace Orbit

variable [TopologicalSpace X]

theorem closed (h : IsClosed {x : X × X | R x.1 x.2}) :
    IsClosed (paths R) := by
  unfold paths
  rw [ofPred_forall]
  refine isClosed_iInter fun i => ?_
  have hc : Continuous (fun z : ℤ → X => (z i, z (i+1))) :=
    (continuous_apply i).prodMk (continuous_apply (i+1))
  exact h.preimage hc

def shift : Orbit R ≃ₜ Orbit R where
  toFun z := ⟨fun i => z.val (i+1), fun i => z.property (i+1)⟩
  invFun z := ⟨fun i => z.val (i-1), fun i => by
    simpa only [sub_add_cancel,add_sub_cancel_right] using z.property (i-1)⟩
  left_inv z := Subtype.ext (funext fun i => congrArg z.val (sub_add_cancel i 1))
  right_inv z := Subtype.ext (funext fun i => congrArg z.val (add_sub_cancel_right i 1))
  continuous_toFun := (continuous_pi fun i : ℤ =>
    (continuous_apply (i+1)).comp (continuous_subtype_val (p := fun z => z ∈ paths R))).subtype_mk _
  continuous_invFun := (continuous_pi fun i : ℤ =>
    (continuous_apply (i-1)).comp (continuous_subtype_val (p := fun z => z ∈ paths R))).subtype_mk _

@[simp] theorem shift_val (z : Orbit R) (i : ℤ) : (shift R z).val i = z.val (i+1) := rfl

variable [CompactSpace X] [MetrizableSpace X] [Nonempty X]

theorem nonempty (h : IsClosed {x : X × X | R x.1 x.2})
    (hs : ∀ x, ∃ y, R x y) : Nonempty (Orbit R) := by
  choose next hnext using hs
  let x : ℕ → X := Nat.rec (Classical.arbitrary X) (fun _ p => next p)
  let u (n : ℕ) (i : ℤ) := x (n+i).toNat
  obtain ⟨z,s,hs',hz⟩ := CompactSpace.tendsto_subseq u
  refine ⟨⟨z, fun i => ?_⟩⟩
  apply h.mem_of_tendsto ((tendsto_pi_nhds.mp hz i).prodMk_nhds
    (tendsto_pi_nhds.mp hz (i+1)))
  filter_upwards [hs'.tendsto_atTop.eventually (eventually_ge_atTop i.natAbs)] with n hn
  change R (x (s n + i).toNat) (x (s n + (i+1)).toNat)
  rw [show (s n + (i+1)).toNat = (s n + i).toNat + 1 by omega]
  exact hnext _

theorem invariant [MeasurableSpace X] [BorelSpace X]
    (h : IsClosed {x : X × X | R x.1 x.2}) (hs : ∀ x, ∃ y, R x y) :
    ∃ μ : Measure (Orbit R), MeasurePreserving (shift R) μ μ ∧
      Measure.Regular μ ∧ IsProbabilityMeasure μ := by
  let _ : Nonempty (Orbit R) := nonempty R h hs
  let _ : CompactSpace (Orbit R) := isCompact_iff_compactSpace.mp (closed R h).isCompact
  exact exists_measurePreserving_probabilityMeasure (shift R).continuous

end Orbit

variable {A : Type*} (S : X → A → X → Prop)

/-- The label at a vertex records its *incoming* edge. -/
def marked (x y : X × A) := S x.1 y.2 y.1

namespace marked

variable [TopologicalSpace X] [TopologicalSpace A] [DiscreteTopology A] [Finite A]

theorem closed (h : ∀ a, IsClosed {x : X × X | S x.1 a x.2}) :
    IsClosed {x : (X × A) × X × A | marked S x.1 x.2} := by
  have he : {x : (X × A) × X × A | marked S x.1 x.2} =
      ⋃ a, {x | x.2.2 = a} ∩ {x | S x.1.1 a x.2.1} := by
    ext x
    simp [marked]
  rw [he]
  refine isClosed_iUnion_of_finite fun a => ?_
  have hc : Continuous (fun x : (X × A) × X × A => (x.1.1, x.2.1)) :=
    continuous_fst.fst.prodMk continuous_snd.fst
  exact (isClosed_eq continuous_snd.snd continuous_const).inter ((h a).preimage hc)

theorem invariant [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace A] [BorelSpace A]
    (h : ∀ a, IsClosed {x : X × X | S x.1 a x.2}) (hs : ∀ x, ∃ a y, S x a y) :
    ∃ μ : Measure (Orbit (marked S)), MeasurePreserving (Orbit.shift (marked S)) μ μ ∧
      Measure.Regular μ ∧ IsProbabilityMeasure μ := by
  obtain ⟨a,_⟩ := hs (Classical.arbitrary X)
  let _ : Nonempty A := ⟨a⟩
  apply Orbit.invariant (marked S) (closed S h)
  intro x
  obtain ⟨b,y,hy⟩ := hs x.1
  exact ⟨(y,b),hy⟩

end marked

end IET.Chart
end
