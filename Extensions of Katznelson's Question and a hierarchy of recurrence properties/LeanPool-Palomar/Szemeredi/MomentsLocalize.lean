module
public import Szemeredi.MomentsMarked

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


/-! ## Closing the enlarged lists under all copies

A single local template for a bit at a given face is used at every node
of that support. Restricting a template that already uses only the
chosen face leaves it literally unchanged. -/

abbrev lawSeeds (d : ℕ) : ProbabilityMeasure (Noise d) := ⟨noise _,inferInstance⟩

abbrev shape (d : ℕ) := (proper d).independent (independent_fields (Node d))

def retain (j : Face d) (u : Aux (Face d)) (v : Node d) : unitInterval :=
  if support v ≤ j then u (support v) else 0

def localNoise (u : Node d) (x : Noise d) : Noise d :=
  retain (support u) (x ∘ cell (address u))

theorem retain_meas (j : Face d) : Measurable (retain j) := by
  apply Measurable.of_eval
  intro v
  by_cases h : support v ≤ j
  · simp only [retain,ite_eq_left h]
    exact measurable_pi_apply _
  simp only [retain,ite_eq_right h]
  exact measurable_const

theorem localNoise_meas (u : Node d) :
    Measurable[field unitInterval (Iic u)] (localNoise u) := by
  let _ : MeasurableSpace (Noise d) := field unitInterval (Iic u)
  apply Measurable.of_eval
  intro v
  by_cases h : support v ≤ support u
  · simp only [localNoise,retain,ite_eq_left h,Function.comp_apply]
    have h' : cell (address u) (support v) ≤ u :=
      (Szemeredi.Seeds.Grid.cell_mono _ h).trans_eq (cell_address u)
    exact measurable_iff_comap_le.mpr
      (le_localField (coordinate unitInterval) (show cell (address u) (support v) ∈ Iic u from h'))
  simp only [localNoise,retain,ite_eq_right h]
  exact measurable_const

theorem localNoise_fixed (u : Node d) (x : Noise d) {v : Node d} (h : v ≤ u) :
    localNoise u x v = x v := by
  have h' := Szemeredi.Seeds.Grid.support_mono h
  rw [localNoise,retain,ite_eq_left h',Function.comp_apply]
  exact congrArg x (cell_of_le (u := v) (x := address u) (i := support u) (by rwa [cell_address]))

theorem localNoise_cell (s : Fin d → ℕ) (i : Face d) (x : Noise d) :
    localNoise (cell s i) x = retain i (x ∘ cell s) := by
  funext v
  rw [localNoise,support_cell,retain,retain]
  by_cases h : support v ≤ i
  · rw [ite_eq_left h,ite_eq_left h]
    have e := cell_of_le (u := cell s (support v)) (x := address (cell s i))
      (i := support (cell s i)) (by rw [cell_address]; exact Szemeredi.Seeds.Grid.cell_mono s h)
    rw [support_cell] at e
    exact congrArg x e
  simp [h]

theorem localNoise_rename (σ : Fin d → Equiv.Perm ℕ) (u : Node d) (x : Noise d) :
    localNoise u (x ∘ rename σ) = localNoise (rename σ u) x := by
  obtain ⟨s,i,rfl⟩ : ∃ s i, u = cell s i := ⟨_,_,(cell_address u).symm⟩
  rw [localNoise_cell,rename_cell,localNoise_cell]
  exact congrArg (retain i) (funext fun v => congrArg x (rename_cell σ s v))

def localize (a : Obs S (Noise d)) (u : Node d) : Obs S (Noise d) :=
  ⟨fun s => localNoise u ⁻¹' a.val s,fun s =>
    field_le _ _ (localNoise_meas u (a.prop s))⟩

theorem localize_at (a : Obs S (Noise d)) (u : Node d) :
    localize a u ∈ (shape d).observations u := fun s => localNoise_meas u (a.prop s)

theorem localize_id {a : Obs S (Noise d)} {u : Node d} (ha : a ∈ (shape d).observations u) :
    localize a u = a := by
  refine Subtype.ext (funext fun s => Set.ext fun x => ?_)
  exact Szemeredi.Seeds.Independent.fixed (X := fun _ : Node d => unitInterval)
    (S := Iic u) (x := localNoise u x) (y := x) (fun _ h => localNoise_fixed u x h) (ha s)

theorem localize_read (a : Obs S (Noise d)) (u : Node d) (s : S) :
    readBit s (localize a u) = readBit s a ∘ localNoise u := by
  funext x
  simp [readBit,localize]

end Szemeredi.Moments.Listing
