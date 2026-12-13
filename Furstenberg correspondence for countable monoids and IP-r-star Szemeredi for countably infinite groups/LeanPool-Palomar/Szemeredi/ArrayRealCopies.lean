module
public import Szemeredi.ArrayRealTemplates

/-!
# Real observations on a proper replicated hierarchy

The hypotheses use entire face variables, indexed by their type.
The common decoder works for all replicas. The statement includes
weak convergence jointly with the binary lists, for every starting
law on the seeds, in particular the reference and the witness laws.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face Hierarchy)
open Szemeredi.Seeds (Obs)
open Szemeredi.Seeds.RealBits (decode encode continuous_decode measurable_encode decode_encode
  abs_decode_le)
open Szemeredi.Seeds.Grid (Node Noise Full cell support roll rename)
open Szemeredi.Graph.Hierarchy (Keys)

variable {d : ℕ} {S X J : Type} [MeasurableSpace X]
    {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ) (F : Family d S)

structure Family.Replicated : Prop where
  hierarchy : ∀ {ν : ProbabilityMeasure (Cell (Face d) X)}, Hierarchy ρ ν →
    ∀ q : Ultrafilter S, Hierarchy (F.bitLaw (lawSeeds d) q) (F.bitLaw (witnessKeys K ν) q)
  exchange : ∀ (q : Ultrafilter S) (p : Fin d → Equiv.Perm ℕ),
    MeasurePreserving (fun z => z ∘ rename p)
      (F.bitLaw (lawSeeds d) q : Measure (Full d (ℕ → Bool)))
      (F.bitLaw (lawSeeds d) q : Measure (Full d (ℕ → Bool)))
  lower : ∀ i : Face d, ∃ e : ℕ → ℕ, ∀ j, i ≤ j →
    ∀ (a : Fin d → ℕ) (z : F.Space) (n : ℕ), F.bits z (cell a i) n = F.bits z (cell a j) (e n)
  at_cell : ∀ s x a i, F.bits (F.lists.encode s x) (cell a i) = F.code s i (x ∘ cell a)

theorem Family.replicated : F.Replicated K where
  hierarchy := fun h => F.bitLaw_hierarchy K h
  exchange := F.bitLaw_exchange
  lower := F.lower_copy
  at_cell := F.bits_cell

def values (f : S → Face d → X → J → ℝ) (s : S) (x : Noise d) (u : Node d) :=
  f s (support u) (roll K x u)

def readings (g : Face d → (ℕ → Bool) → J → ℝ) (z : F.Space) (u : Node d) :=
  g (support u) (F.bits z u)

local instance realJointBorel [Countable J] :
    BorelSpace ((Node d → ℕ → Bool) × (Node d → J → ℝ)) := by
  let _ : BorelSpace (Node d → ℕ → Bool) := inferInstance
  let _ : BorelSpace (Node d → J → ℝ) := inferInstance
  let _ : SecondCountableTopology (Node d → ℕ → Bool) := inferInstance
  let _ : SecondCountableTopology (Node d → J → ℝ) := inferInstance
  exact inferInstanceAs (BorelSpace ((Node d → ℕ → Bool) × (Node d → J → ℝ)))

local instance realJointOpens [Countable J] :
    OpensMeasurableSpace ((Node d → ℕ → Bool) × (Node d → J → ℝ)) := by
  let _ : BorelSpace ((Node d → ℕ → Bool) × (Node d → J → ℝ)) := realJointBorel
  infer_instance

structure Family.RealGrid [Countable J] (C : Face d → J → ℝ)
    (f : S → Face d → X → J → ℝ) (g : Face d → (ℕ → Bool) → J → ℝ) : Prop where
  replicated : F.Replicated K
  continuous : ∀ i, Continuous (g i)
  bound : ∀ i b j, |g i b j| ≤ C i j
  at_node : ∀ u, Measurable[F.node u] (fun z => readings F g z u)
  recover : ∀ s x, readings F g (F.lists.encode s x) = values K f s x
  law : ∀ (σ : ProbabilityMeasure (Noise d)) (q : Ultrafilter S),
    Tendsto (fun s => σ.map (values K f s)) (q : Filter S)
      (𝓝 ((F.lists.law σ q).map (readings F g)))
  joint : ∀ (σ : ProbabilityMeasure (Noise d)) (q : Ultrafilter S),
    Tendsto (fun s => σ.map (fun x => (F.bits (F.lists.encode s x), values K f s x))) (q : Filter S)
      (𝓝 ((F.lists.law σ q).map (fun z => (F.bits z, readings F g z))))

/-- Replicated form of the enlargement lemma. The initial set of
tests can include any other countable observations, including the
codes for moving standard labels. -/
theorem replicated_real_enlargement [Countable J] (C : Face d → J → ℝ)
    (hc : ∀ i j, 0 ≤ C i j) (f : S → Face d → X → J → ℝ)
    (hf : ∀ s i j, Measurable (fun x => f s i x j))
    (hb : ∀ s i x j, |f s i x j| ≤ C i j)
    {base : Set (Obs S (Noise d))} (hbase : base.Countable) :
    ∃ (F : Family d S) (g : Face d → (ℕ → Bool) → J → ℝ),
      base ⊆ F.lists.tests ∧ F.RealGrid K C f g := by
  let R : Templates S d X J :=
    ⟨fun s i x j => encode (C i j) (f s i x j),
      fun s i j => (measurable_encode _).comp (hf s i j)⟩
  obtain ⟨F,hF⟩ := choose_family (hbase.union (R.countable K))
  obtain ⟨e,he⟩ := R.select K F (Subset.trans subset_union_right hF)
  let g := fun (i : Face d) (b : ℕ → Bool) j => decode (C i j) (b ∘ e i j)
  have hg : ∀ i, Continuous (g i) := fun i => continuous_pi fun j =>
    (continuous_decode _).comp (continuous_pi fun n => continuous_apply (e i j n))
  have hg' : Continuous (readings F g) := continuous_pi fun u =>
    (hg _).comp ((continuous_apply u).comp F.bits_continuous)
  have hr : ∀ s x, readings F g (F.lists.encode s x) = values K f s x := by
    intro s x
    funext u j
    have he' : F.bits (F.lists.encode s x) u ∘ e (support u) j =
        encode (C (support u) j) (f s (support u) (roll K x u) j) := funext (he s x u j)
    change decode (C (support u) j) (F.bits (F.lists.encode s x) u ∘ e (support u) j) = _
    rw [he']
    exact decode_encode (hb s (support u) _ j)
  refine ⟨F,g,Subset.trans subset_union_left hF,F.replicated K,hg,
    fun i b j => abs_decode_le (hc i j) _,fun u => (hg _).measurable.comp (F.bits_meas u),hr,
    fun σ q => F.lists.readout_tendsto σ q hg' hr, ?_⟩
  exact fun σ q => F.lists.readout_tendsto σ q (F.bits_continuous.prodMk hg')
    (fun s x => Prod.ext rfl (hr s x))

end Szemeredi.Moments.Listing
