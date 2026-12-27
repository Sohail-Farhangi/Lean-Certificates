module
public import Szemeredi.MomentsLocalize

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


/-! ## A common sequence of bits at every entire face -/

structure Family (d : ℕ) (S : Type) where
  lists : Lists S (Noise d)
  enumerate : ℕ → lists.tests
  full : Function.Surjective enumerate
  closed : ∀ a ∈ lists.tests, ∀ u, localize a u ∈ lists.tests
  hierarchy : ∀ q : Ultrafilter S, lists.Hierarchy (μ := lawSeeds d) (shape d) q

theorem choose_family {C : Set (Obs S (Noise d))} (h : C.Countable) :
    ∃ F : Family d S, C ⊆ F.lists.tests := by
  let b : Obs S (Noise d) := ⟨fun _ => ∅,fun _ => MeasurableSet.empty⟩
  obtain ⟨L,hb,hc,hh⟩ := Szemeredi.Seeds.enlargement (μ := lawSeeds d) (shape d)
    (fun a : Obs S (Noise d) => range (localize a)) (fun _ => countable_range _) (h.insert b)
  have : Nonempty L.tests := ⟨⟨b,hb (mem_insert _ _)⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat L.tests
  exact ⟨⟨L,e,he,fun a ha u => hc a ha (mem_range_self u),hh⟩,fun _ ha => hb (mem_insert_of_mem _ ha)⟩

namespace Family

variable (F : Family d S)

abbrev Space := F.lists.Space

abbrev node (u : Node d) := F.lists.node (μ := lawSeeds d) (shape d) u

theorem monotone : Monotone F.node := by
  intro i j h
  refine F.lists.visible_mono fun ⦃a⦄ ha s => ?_
  exact Grid.field_mono (Iic_subset_Iic.mpr h) _ (ha s)

def bits (y : F.Space) (u : Node d) (n : ℕ) : Bool :=
  F.lists.coord (localize (F.enumerate n).val u) y

theorem bits_continuous : Continuous F.bits :=
  continuous_pi fun _ => continuous_pi fun _ => F.lists.continuous_coord _

theorem bits_index {u : Node d} {a : Obs S (Noise d)}
    (ha : a ∈ F.lists.tests) (hu : a ∈ (shape d).observations u) :
    ∃ n, (fun y => F.bits y u n) = F.lists.coord a := by
  obtain ⟨n,hn⟩ := F.full ⟨a,ha⟩
  exact ⟨n,by simp only [bits,hn,localize_id hu]⟩

theorem bits_meas (u : Node d) : Measurable[F.node u] (fun y => F.bits y u) := by
  let _ := F.node u
  apply Measurable.of_eval
  intro n
  apply measurable_to_bool
  exact event_meas F.lists.coord (G := F.lists.tests ∩ (shape d).observations u) (i := localize (F.enumerate n).val u)
    ⟨F.closed _ (F.enumerate n).prop u,localize_at _ u⟩

theorem bits_field (u : Node d) : observed (fun y => F.bits y u) = F.node u := by
  refine le_antisymm (F.bits_meas u).comap_le (generateFrom_le ?_)
  rintro _ ⟨a,⟨ha,hu⟩,rfl⟩
  obtain ⟨n,h⟩ := F.bits_index ha hu
  let a₀ := fun y => F.bits y u
  have he : event F.lists.coord a = a₀ ⁻¹' {z | z n = true} := by
    ext y
    exact iff_of_eq (congrArg (· = true) (congrFun h y).symm)
  rw [he]
  exact ⟨_,(measurable_pi_apply n) (measurableSet_singleton true),rfl⟩

def code (s : S) (i : Face d) (u : Aux (Face d)) (n : ℕ) :=
  readBit s (F.enumerate n).val (retain i u)

theorem code_meas (s : S) (i : Face d) : Measurable (F.code s i) :=
  Measurable.of_eval fun n =>
    (Szemeredi.Seeds.measurable_readBit _ (F.enumerate n).val).comp (retain_meas i)

theorem bits_eval (s : S) (x : Noise d) (u : Node d) (n : ℕ) :
    F.bits (F.lists.encode s x) u n = readBit s (F.enumerate n).val (localNoise u x) := by
  have he := F.lists.coord_encode (F.closed _ (F.enumerate n).prop u) s
  rw [localize_read] at he
  exact congrFun he x

theorem bits_cell (s : S) (x : Noise d) (a : Fin d → ℕ) (i : Face d) :
    F.bits (F.lists.encode s x) (cell a i) = F.code s i (x ∘ cell a) := by
  funext n
  rw [F.bits_eval,localNoise_cell]
  rfl

theorem bits_rename (s : S) (x : Noise d) (σ : Fin d → Equiv.Perm ℕ) :
    F.bits (F.lists.encode s (x ∘ rename σ)) = F.bits (F.lists.encode s x) ∘ rename σ := by
  funext u n
  simp only [Function.comp_apply,bits_eval,localNoise_rename]

end Family
end Szemeredi.Moments.Listing
