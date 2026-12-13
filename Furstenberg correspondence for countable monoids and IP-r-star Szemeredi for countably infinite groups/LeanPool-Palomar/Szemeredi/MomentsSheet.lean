module
public import Szemeredi.MomentsArchive
public import Szemeredi.MomentsFixed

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


/-! ## Presentations of the enlarged law -/

abbrev Sheet := F.Space × Pair (Node d) X

def stage (s : S) (x : Noise d) : Sheet (X := X) F :=
  (F.lists.encode s x,roll K x,(whole (replicate D)).act s (roll K x))

def combine (z : Sheet (X := X) F) (u : Node d) : Record X :=
  (z.2.1 u,z.2.2 u,F.bits z.1 u)

def run (s : S) : Noise d → Full d (Record X) := combine F ∘ stage K D F s

theorem stage_meas (s : S) : Measurable (stage K D F s) :=
  (F.lists.measurable_encode s).prodMk ((roll_meas K).prodMk
    (((whole (replicate D)).meas s).comp (roll_meas K)))

omit [Semigroup S] in
theorem combine_meas : Measurable (combine (X := X) F) :=
  Measurable.of_eval fun u =>
    ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)).prodMk
        (((measurable_pi_apply u).comp F.bits_continuous.measurable).comp measurable_fst))

theorem run_meas (s : S) : Measurable (run K D F s) :=
  (combine_meas F).comp (stage_meas K D F s)

theorem run_cell (s : S) (x : Noise d) (a : Fin d → ℕ) (i : Face d) :
    run K D F s x (cell a i) =
      (roll K x (cell a i),D.act s i (roll K x (cell a i)),F.code s i (x ∘ cell a)) := by
  simp only [run,combine,stage,whole,replicate,Function.comp_apply,support_cell,F.bits_cell]

theorem run_rename (s : S) (x : Noise d) (p : Fin d → Equiv.Perm ℕ) :
    run K D F s (x ∘ rename p) = run K D F s x ∘ rename p := by
  funext u
  have e : support (rename p u) = support u := by
    refine Subtype.ext (Finset.ext fun i => ?_)
    cases he : u.val i <;> simp [rename,he]
  simp only [run,combine,stage,whole,replicate,Function.comp_apply,
    F.bits_rename,roll_equivariant,e]

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]

instance recordBorel : BorelSpace (Record X) := by
  let _ : BorelSpace (ℕ → Bool) := inferInstance
  let _ : BorelSpace (X × (ℕ → Bool)) := inferInstance
  exact inferInstanceAs (BorelSpace (X × X × (ℕ → Bool)))

omit mx [Semigroup S] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
theorem combine_continuous : Continuous (combine (X := X) F) :=
  continuous_pi fun u =>
    ((continuous_apply u).comp (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_apply u).comp (continuous_snd.comp continuous_snd)).prodMk
        (((continuous_apply u).comp F.bits_continuous).comp continuous_fst))

def joint : ProbabilityMeasure (Sheet (X := X) F) :=
  limit q (fun s => σ.map (stage K D F s))

def law : ProbabilityMeasure (Full d (Record X)) :=
  limit q (fun s => σ.map (run K D F s))

theorem lists_mp : MeasurePreserving Prod.fst (joint K D F σ q : Measure (Sheet (X := X) F))
    (F.lists.law σ q : Measure F.Space) :=
  compare_readings q σ (stage_meas K D F) continuous_fst (fun _ => rfl)

theorem physical_mp {α : ProbabilityMeasure (Full d X)}
    (h : MeasurePreserving (roll K) (σ : Measure (Noise d)) (α : Measure (Full d X))) :
    MeasurePreserving (fun z => (old z,newGrid z)) (law K D F σ q : Measure (Full d (Record X)))
      (measureGraph (replicate D) q α) := by
  have ht : Continuous (fun z : Full d (Record X) => (old z,newGrid z)) :=
    (continuous_pi fun i => continuous_fst.comp (continuous_apply i)).prodMk
      (continuous_pi fun i => continuous_fst.comp (continuous_snd.comp (continuous_apply i)))
  apply limit_map q ht
  intro s
  exact pushed (run_meas K D F s) ht.measurable (((whole (replicate D)).mp α s).comp h)

theorem combine_mp : MeasurePreserving (combine F)
    (joint K D F σ q : Measure (Sheet (X := X) F))
    (law K D F σ q : Measure (Full d (Record X))) :=
  compare_readings q σ (stage_meas K D F) (combine_continuous F) (fun _ => rfl)

theorem exchange (p : Fin d → Equiv.Perm ℕ) :
    MeasurePreserving (fun z => z ∘ rename p)
      (law K D F (lawSeeds d) q : Measure (Full d (Record X)))
      (law K D F (lawSeeds d) q : Measure (Full d (Record X))) := by
  have ht : Continuous (fun z : Full d (Record X) => z ∘ rename p) :=
    continuous_pi fun i => continuous_apply (rename p i)
  apply limit_map q ht
  intro s
  have hm : MeasurePreserving (run K D F s) (noise (Node d))
      ((lawSeeds d).map (run K D F s) : Measure (Full d (Record X))) :=
    ⟨run_meas K D F s,rfl⟩
  apply pushed (run_meas K D F s) ht.measurable
  have he : (fun z : Full d (Record X) => z ∘ rename p) ∘ run K D F s =
      run K D F s ∘ fun x => x ∘ rename p :=
    funext fun x => (run_rename K D F s x p).symm
  rw [he]
  exact hm.comp (Szemeredi.Seeds.Grid.noise_on (Szemeredi.Seeds.Grid.rename_inj p))

end Szemeredi.Moments.Listing
