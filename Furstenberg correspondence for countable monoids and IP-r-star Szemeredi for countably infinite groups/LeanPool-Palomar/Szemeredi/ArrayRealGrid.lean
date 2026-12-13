module
public import Szemeredi.ArrayRealEnlargement
public import Szemeredi.MomentsInserted

/-!
# A common binary list on the replicated grid

A parent list is a literal subsequence of coordinates of a containing
list, with one index map independent of the copy and the time.
The joint law of the lists is exchangeable. The entire face on a
witness cell retains its reference marginal.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face Hierarchy)
open Szemeredi.Seeds (Obs readBit)
open Szemeredi.Seeds.Grid (Node Noise Full cell support roll roll_cell noise rename)
open Szemeredi.Graph.Hierarchy (Keys)

variable {d : ℕ} {S X : Type}

theorem localNoise_restrict {i j : Face d} (h : i ≤ j) (a : Fin d → ℕ) (x : Noise d) :
    localNoise (cell 0 i) (localNoise (cell a j) x) = localNoise (cell a i) x := by
  rw [localNoise_cell, localNoise_cell, localNoise_cell]
  funext v
  by_cases hv : support v ≤ i
  · simp only [retain, Function.comp_apply, Szemeredi.Seeds.Grid.support_cell, hv, hv.trans h,
      ite_true]
  simp [retain,hv]

theorem localize_restrict {i j : Face d} (h : i ≤ j) (a : Fin d → ℕ) (b : Obs S (Noise d)) :
    localize (localize b (cell 0 i)) (cell a j) = localize b (cell a i) := by
  refine Subtype.ext (funext fun s => Set.ext fun x => ?_)
  change localNoise (cell 0 i) (localNoise (cell a j) x) ∈ b.val s ↔ _
  rw [localNoise_restrict h]
  rfl

theorem roll_restrict [MeasurableSpace X] {ρ : ProbabilityMeasure (Cell (Face d) X)}
    (K : Keys ρ) (x : Noise d) (u : Node d) :
    roll K (localNoise u x) (cell 0 (support u)) = roll K x u := by
  change (roll K (localNoise u x) ∘ cell 0) (support u) = _
  rw [roll_cell, roll]
  apply K.replay_agree
  intro j hj
  simp only [Function.comp_apply,localNoise,retain,Szemeredi.Seeds.Grid.support_cell]
  exact ite_eq_left hj

namespace Family

variable (F : Family d S)

theorem lower_copy (i : Face d) :
    ∃ e : ℕ → ℕ, ∀ j, i ≤ j → ∀ (a : Fin d → ℕ) (z : F.Space) (n : ℕ),
      F.bits z (cell a i) n = F.bits z (cell a j) (e n) := by
  choose e he using fun n => F.full
    ⟨localize (F.enumerate n).val (cell 0 i), F.closed _ (F.enumerate n).prop _⟩
  refine ⟨e, fun j hij a z n => ?_⟩
  simp only [bits,he,localize_restrict hij]

def bitLaw (σ : ProbabilityMeasure (Noise d)) (q : Ultrafilter S) :
    ProbabilityMeasure (Full d (ℕ → Bool)) :=
  (F.lists.law σ q).map F.bits

theorem bitLaw_mp (σ : ProbabilityMeasure (Noise d)) (q : Ultrafilter S) :
    MeasurePreserving F.bits (F.lists.law σ q : Measure F.Space)
      (F.bitLaw σ q : Measure (Full d (ℕ → Bool))) :=
  ⟨F.bits_continuous.measurable,rfl⟩

theorem bitLaw_tendsto (σ : ProbabilityMeasure (Noise d)) (q : Ultrafilter S) :
    Tendsto (fun s => σ.map (F.bits ∘ F.lists.encode s)) (q : Filter S)
      (𝓝 (F.bitLaw σ q)) :=
  F.lists.readout_tendsto σ q F.bits_continuous (fun _ _ => rfl)

theorem bitLaw_hierarchy [MeasurableSpace X] {ρ ν : ProbabilityMeasure (Cell (Face d) X)}
    (K : Keys ρ) (h : Hierarchy ρ ν) (q : Ultrafilter S) :
    Hierarchy (F.bitLaw (lawSeeds d) q) (F.bitLaw (witnessKeys K ν) q) := by
  refine Szemeredi.Graph.hierarchy_map (F.bitLaw_mp _ q) (F.bitLaw_mp _ q)
    (M := F.node) F.bits_field F.monotone (F.relative q) ?_
  intro u
  have hm : Measurable (fun x => F.bits x u) := (measurable_pi_apply u).comp F.bits_continuous.measurable
  ext B hB
  rw [Measure.map_apply hm hB,Measure.map_apply hm hB]
  exact (F.lists.witness_face (μ := lawSeeds d) (shape d) u _ (agree_witness K h u) q _
    (F.bits_meas u hB)).symm

theorem bitLaw_exchange (q : Ultrafilter S) (p : Fin d → Equiv.Perm ℕ) :
    MeasurePreserving (fun z => z ∘ rename p)
      (F.bitLaw (lawSeeds d) q : Measure (Full d (ℕ → Bool)))
      (F.bitLaw (lawSeeds d) q : Measure (Full d (ℕ → Bool))) := by
  let α := lawSeeds d
  let T := fun z : Full d (ℕ → Bool) => z ∘ rename p
  have ht : Continuous T := continuous_pi fun i => continuous_apply (rename p i)
  refine ⟨ht.measurable, congrArg ProbabilityMeasure.toMeasure
    (show (F.bitLaw α q).map T = F.bitLaw α q from ?_)⟩
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (F.bitLaw_tendsto α q) ht
  refine tendsto_nhds_unique hc ((F.bitLaw_tendsto α q).congr' ?_)
  refine Eventually.of_forall fun s => ProbabilityMeasure.toMeasure_injective ?_
  let g := F.bits ∘ F.lists.encode s
  have hg : Measurable g := F.bits_continuous.measurable.comp (F.lists.measurable_encode s)
  have he : T ∘ g = g ∘ (fun x => x ∘ rename p) := funext fun x => (F.bits_rename s x p).symm
  have hp := Szemeredi.Seeds.Grid.noise_on (Szemeredi.Seeds.Grid.rename_inj p)
  change (noise _).map g = ((noise _).map g).map T
  rw [Measure.map_map ht.measurable hg, he, ← Measure.map_map hg hp.measurable, hp.map_eq]

end Family
end Szemeredi.Moments.Listing
