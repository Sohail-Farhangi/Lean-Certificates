module
public import Szemeredi.MomentsSheet

@[expose] public section
noncomputable section
open MeasureTheory Filter Set MeasurableSpace TopologicalSpace
open scoped Topology Classical
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi Obs readBit Lists)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le
  Noise noise Full roll gridRef rename rename_cell proper independent_fields)
open Szemeredi.Graph.Hierarchy (Keys Aux)

variable {d : ℕ} {S X : Type}

open Szemeredi.Seeds.Table (event event_meas)
open Szemeredi.Seeds.Grid (roll_local roll_meas roll_equivariant gridRef_mp)
open Szemeredi.Graph (comap_field coord_le relative_map)

variable [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)}
  (K : Keys ρ) (D : FaceAction S (Face d) X)

open Szemeredi.Graph (limit limit_fixed limit_map)
open Szemeredi.Moments.Grid (Pair replicate measureGraph whole)

variable (F : Family d S) (σ : ProbabilityMeasure (Noise d)) (q : Ultrafilter S)
variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
variable [StandardBorelSpace X] [Nonempty X]


/-! ## Recovering arbitrary physical variables from the compact list law -/

def read (b : Bool) (u : Node d) (z : Sheet (X := X) F) :=
  if b then z.2.2 u else z.2.1 u

omit mx [Semigroup S] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem read_continuous (b : Bool) (u : Node d) :
    Continuous (read (X := X) F b u) := by
  cases b
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem read_stage (b : Bool) (u : Node d) (s : S) :
    read F b u ∘ stage K D F s = moving K D b s u := by cases b <;> rfl

def Good : Prop :=
  ∀ u, MeasurePreserving (fun x => roll K x u) (σ : Measure (Noise d))
    (D.marg (support u) : Measure X)

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem Good.moving_mp (hg : Good K D σ) (b : Bool) (s : S) (u : Node d) :
    MeasurePreserving (moving K D b s u) (σ : Measure (Noise d))
      (D.marg (support u) : Measure X) := by
  cases b
  · exact hg u
  exact (D.mp s _).comp (hg u)

set_option maxHeartbeats 1150000 in
theorem decode_ae (hc : Captures K D F) (hg : Good K D σ)
    (b : Bool) (u : Node d) :
    ∀ᵐ z ∂(joint K D F σ q : Measure (Sheet (X := X) F)),
      restore K D F b u z.1 = read F b u z := by
  let g := recorded K D F b u ∘ (Prod.fst : Sheet (X := X) F → F.Space)
  have hp (s : S) :
      MeasurePreserving (read F b u ∘ stage K D F s) (σ : Measure (Noise d))
        (D.marg (support u) : Measure X) := by
    rw [read_stage]
    exact hg.moving_mp K D σ b s u
  have he (s : S) (x : Noise d) :
      g (stage K D F s x) = mapNatBool X (read F b u (stage K D F s x)) := by
    rw [show read F b u (stage K D F s x) = moving K D b s u x from
      congrFun (read_stage K D F b u s) x]
    exact recorded_eval K D F hc b u s x
  have h := kept_reading q σ (stage_meas K D F) (read_continuous F b u)
    ((recorded_continuous K D F b u).comp continuous_fst) (measurable_mapNatBool X) hp he
  filter_upwards [h] with z hz
  let e := (measurable_mapNatBool X).measurableEmbedding (injective_mapNatBool X)
  exact (congrArg e.invFun hz).trans (e.leftInverse_invFun _)

theorem decoded_mp (hc : Captures K D F) (hg : Good K D σ) :
    MeasurePreserving (decoded K D F) (F.lists.law σ q : Measure F.Space)
      (law K D F σ q : Measure (Full d (Record X))) := by
  have hm := decoded_meas K D F hc
  have he : decoded K D F ∘ Prod.fst =ᵐ[(joint K D F σ q : Measure (Sheet (X := X) F))]
      combine F := by
    filter_upwards [ae_all_iff.mpr (decode_ae K D F σ q hc hg false),
      ae_all_iff.mpr (decode_ae K D F σ q hc hg true)] with z hx hy
    exact funext fun u => Prod.ext (hx u) (Prod.ext (hy u) rfl)
  refine ⟨hm,?_⟩
  rw [← (lists_mp K D F σ q).map_eq,Measure.map_map hm measurable_fst,Measure.map_congr he]
  exact (combine_mp K D F σ q).map_eq

theorem hierarchy_of_good (hc : Captures K D F)
    (hr : Good K D (lawSeeds d)) (hg : Good K D σ)
    (he : ∀ u A, MeasurableSet[(shape d).field u] A →
      (σ : Measure (Noise d)) A = noise (Node d) A) :
    Hierarchy (law K D F (lawSeeds d) q) (law K D F σ q) :=
  F.hierarchy_image (restore_local K D F hc false) (restore_local K D F hc true)
    (decoded_mp K D F (lawSeeds d) q hc hr) (decoded_mp K D F σ q hc hg) he

end Szemeredi.Moments.Listing
