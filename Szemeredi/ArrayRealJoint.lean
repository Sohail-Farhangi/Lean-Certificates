module
public import Szemeredi.ArrayRealLabels

/-!
# Simultaneous enlargement with moving standard labels

The real bounds may vary with both the type and the observation. Each
standard label whose distribution is fixed has that distribution after
decoding the limiting lists. Constant-in-time labels are included.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter MeasurableSpace
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face)
open Szemeredi.Seeds (Obs)
open Szemeredi.Seeds.Lists (labelInverse labelInverse_measurable labelInverse_apply)
open Szemeredi.Seeds.Grid (Node Noise support roll)
open Szemeredi.Graph.Hierarchy (Keys)

variable {d : ℕ} {S X J A Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

def labelCode (F : Family d S) (r : Face d → (ℕ → Bool) → A → ℕ → Bool)
    (u : Node d) (a : A) (z : F.Space) : ℕ → Bool :=
  r (support u) (F.bits z u) a

def labelValue (b : S → Face d → X → A → Y) (u : Node d) (a : A) (s : S) (x : Noise d) : Y :=
  b s (support u) (roll K x u) a

structure Family.LabelGrid (F : Family d S) (b : S → Face d → X → A → Y)
    (r : Face d → (ℕ → Bool) → A → ℕ → Bool) : Prop where
  continuous : ∀ i a, Continuous (fun w => r i w a)
  at_node : ∀ u a, Measurable[F.node u] (labelInverse Y ∘ labelCode F r u a)
  recover : ∀ u a s x, labelInverse Y (labelCode F r u a (F.lists.encode s x)) =
    labelValue K b u a s x
  fixed : ∀ u a (σ : ProbabilityMeasure (Noise d)) (τ : ProbabilityMeasure Y),
    (∀ s, MeasurePreserving (labelValue K b u a s) (σ : Measure (Noise d)) (τ : Measure Y)) →
    ∀ q : Ultrafilter S, MeasurePreserving (labelInverse Y ∘ labelCode F r u a)
      (F.lists.law σ q : Measure F.Space) (τ : Measure Y) ∧
    ∀ᵐ z ∂(F.lists.law σ q : Measure F.Space),
      mapNatBool Y (labelInverse Y (labelCode F r u a z)) = labelCode F r u a z

/-- Enlargement on a proper hierarchy with countably many prescribed real
functions and standard labels per type. All replicas use the same readout. -/
theorem joint_enlargement [Countable J] [Countable A] (C : Face d → J → ℝ)
    (hc : ∀ i j, 0 ≤ C i j) (f : S → Face d → X → J → ℝ)
    (hf : ∀ s i j, Measurable (fun x => f s i x j))
    (hb : ∀ s i x j, |f s i x j| ≤ C i j)
    (b : S → Face d → X → A → Y) (hm : ∀ s i a, Measurable (fun x => b s i x a))
    {base : Set (Obs S (Noise d))} (hbase : base.Countable) :
    ∃ (F : Family d S) (g : Face d → (ℕ → Bool) → J → ℝ) (r : Face d → (ℕ → Bool) → A → ℕ → Bool),
      base ⊆ F.lists.tests ∧ F.RealGrid K C f g ∧ F.LabelGrid K b r := by
  let R : Templates S d X A :=
    ⟨fun s i x a => mapNatBool Y (b s i x a),
      fun s i a => (measurable_mapNatBool Y).comp (hm s i a)⟩
  obtain ⟨F,g,hF,hg⟩ := replicated_real_enlargement K C hc f hf hb (hbase.union (R.countable K))
  obtain ⟨e,he⟩ := R.select K F (Subset.trans subset_union_right hF)
  let r := fun i (w : ℕ → Bool) a => w ∘ e i a
  have hr : ∀ i a, Continuous (fun w => r i w a) :=
    fun i a => continuous_pi fun n => continuous_apply (e i a n)
  have hcode : ∀ u a s x, labelCode F r u a (F.lists.encode s x) =
      mapNatBool Y (labelValue K b u a s x) := fun u a s x => funext (he s x u a)
  refine ⟨F,g,r,Subset.trans subset_union_left hF,hg,hr,?_,?_,?_⟩
  · exact fun u a => labelInverse_measurable.comp ((hr _ a).measurable.comp (F.bits_meas u))
  · intro u a s x
    rw [hcode, labelInverse_apply]
  · intro u a σ τ hs q
    have ht : Continuous (labelCode F r u a) :=
      (hr _ a).comp ((continuous_apply u).comp F.bits_continuous)
    exact F.lists.fixed_label σ q τ ht (hcode u a) hs

end Szemeredi.Moments.Listing
