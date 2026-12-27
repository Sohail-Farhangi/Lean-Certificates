module
public import Szemeredi.MomentsRecording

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


/-! ## Preserving the old and moving physical variables in a binary list -/

def moving (b : Bool) (s : S) (u : Node d) (x : Noise d) : X :=
  if b then D.act s (support u) (roll K x u) else roll K x u

theorem moving_local (b : Bool) (s : S) (u : Node d) :
    Measurable[(shape d).field u] (moving K D b s u) := by
  cases b
  · exact roll_local K u
  exact (D.mp s (support u)).measurable.comp (roll_local K u)

theorem moving_meas (b : Bool) (s : S) (u : Node d) :
    Measurable (moving K D b s u) :=
  (moving_local K D b s u).mono ((shape d).le u) le_rfl

variable [StandardBorelSpace X]

def recordBit (b : Bool) (u : Node d) (n : ℕ) : Obs S (Noise d) :=
  ⟨fun s => {x | mapNatBool X (moving K D b s u x) n = true},
    fun s => (((measurable_pi_apply n).comp (measurable_mapNatBool X)).comp
      (moving_meas K D b s u)) (measurableSet_singleton true)⟩

theorem recordBit_local (b : Bool) (u : Node d) (n : ℕ) :
    recordBit K D b u n ∈ (shape d).observations u :=
  fun s => (((measurable_pi_apply n).comp (measurable_mapNatBool X)).comp
    (moving_local K D b s u)) (measurableSet_singleton true)

def Captures (F : Family d S) : Prop :=
  ∀ b u n, recordBit K D b u n ∈ F.lists.tests

theorem capture : ∃ F, Captures K D F := by
  let a : Bool × Node d × ℕ → Obs S (Noise d) := fun z => recordBit K D z.1 z.2.1 z.2.2
  obtain ⟨F,hF⟩ := choose_family (countable_range a)
  exact ⟨F,fun b u n => hF (mem_range_self (b,u,n))⟩

variable (F : Family d S)

def recorded (b : Bool) (u : Node d) (y : F.Space) (n : ℕ) :=
  F.lists.coord (recordBit K D b u n) y

theorem recorded_continuous (b : Bool) (u : Node d) :
    Continuous (recorded K D F b u) := continuous_pi fun _ => F.lists.continuous_coord _

theorem recorded_local (h : Captures K D F) (b : Bool) (u : Node d) :
    Measurable[F.node u] (recorded K D F b u) := by
  let _ := F.node u
  apply Measurable.of_eval
  intro n
  apply measurable_to_bool
  exact event_meas F.lists.coord (G := F.lists.tests ∩ (shape d).observations u)
    (i := recordBit K D b u n) ⟨h b u n,recordBit_local K D b u n⟩

theorem recorded_eval (h : Captures K D F) (b : Bool) (u : Node d) (s : S) (x : Noise d) :
    recorded K D F b u (F.lists.encode s x) = mapNatBool X (moving K D b s u x) := by
  funext n
  rw [recorded,show F.lists.coord (recordBit K D b u n) (F.lists.encode s x) =
    readBit s (recordBit K D b u n) x from congrFun (F.lists.coord_encode (h b u n) s) x]
  simp [readBit,recordBit]
  exact Bool.eq_iff_iff.mpr (@decide_eq_true_iff (x ∈ (recordBit K D b u n).val s) (Classical.propDecidable _))

variable [Nonempty X]

def restore (b : Bool) (u : Node d) : F.Space → X :=
  ((measurable_mapNatBool X).measurableEmbedding (injective_mapNatBool X)).invFun ∘
    recorded K D F b u

theorem restore_local (h : Captures K D F) (b : Bool) (u : Node d) :
    Measurable[F.node u] (restore K D F b u) :=
  ((measurable_mapNatBool X).measurableEmbedding (injective_mapNatBool X)).measurable_invFun.comp
    (recorded_local K D F h b u)

theorem restore_eval (h : Captures K D F) (b : Bool) (u : Node d) (s : S) (x : Noise d) :
    restore K D F b u (F.lists.encode s x) = moving K D b s u x := by
  rw [restore,Function.comp_apply,recorded_eval K D F h]
  exact ((measurable_mapNatBool X).measurableEmbedding (injective_mapNatBool X)).leftInverse_invFun _

def decoded := F.assemble (restore K D F false) (restore K D F true)

theorem decoded_meas (h : Captures K D F) : Measurable (decoded K D F) :=
  F.assemble_meas (restore_local K D F h false) (restore_local K D F h true)

end Szemeredi.Moments.Listing
