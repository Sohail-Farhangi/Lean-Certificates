module
public import Szemeredi.ArrayResidual
public import Szemeredi.ArrayRekey

/-! # Collecting each proper support from the distinguished observation -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)
open Graph.Lift

variable {d : ℕ} {X M : Type} [MeasurableSpace X] [MeasurableSpace M]

def originAt (s : Fin d → ℕ) (z : Source d M) : Pack d M :=
  (z.1 ∘ cell s,z.2 ∘ branch s)

def segment (j : Face d) : Set (Node d) := {u | zeroSupport u ≤ j}

def separate (base : M) (z : Pack d M) (j : Face d) : Pack d M :=
  (pad base id (Iic j) z.1,pad 0 id (segment j) z.2)

omit [MeasurableSpace M] in
theorem view_eq (base : M) (s : Fin d → ℕ) : view base s = separate base ∘ originAt s := rfl

def diagonal (z : Cell (Face d) (Pack d M)) : Cell (Face d) M := fun j => (z j).1 j

theorem diagonal_meas : Measurable (diagonal (d := d) (M := M)) :=
  Measurable.of_eval fun j => (measurable_pi_apply _).comp
    (measurable_fst.comp (measurable_pi_apply j))

omit [MeasurableSpace M] in
theorem diagonal_eq (base : M) (z : Pack d M) : diagonal (separate base z) = z.1 := by
  funext j
  simp [diagonal,separate,pad]

def flatten (y : Cell (Face d) (Full d X)) : Full d X := fun u => y (zeroSupport u) u

def panel (b : X) (y : Full d X) (j : Face d) : Full d X := pad b id (segment j) y

theorem flatten_meas : Measurable (flatten (d := d) (X := X)) :=
  Measurable.of_eval fun u => (measurable_pi_apply u).comp (measurable_pi_apply (zeroSupport u))

omit [MeasurableSpace X] in
theorem flatten_panel (b : X) (y : Full d X) : flatten (panel b y) = y := by
  funext u
  simp [flatten,panel,pad,segment]

theorem pad_meas {J I : Type} (base : X) (e : I → J) (C : Set I) :
    Measurable (pad base e C) :=
  measurable_iff_comap_le.mpr ((pad_field base e C).le.trans (Graph.Hierarchy.field_le _ _))

theorem panel_meas (b : X) : Measurable (panel (d := d) b) :=
  Measurable.of_eval fun _ => pad_meas _ _ _

omit [MeasurableSpace X] in
theorem panel_reads (b : X) {Ω : Type} (y : Ω → Full d X) :
    Reads (fun s w => panel b (y w ∘ branch s)) := by
  intro j x y' he w
  funext v
  by_cases hv : zeroSupport v ≤ j
  · simp [panel,pad,segment,hv,branch_eq hv he]
  simp [panel,pad,segment,hv]

abbrev information (M : Type) [MeasurableSpace M] (j : Face d) :=
  (field M (Iic j)).prod (field unitInterval (segment j))

theorem separate_local (base : M) (j : Face d) :
    Measurable[information M j,field (Pack d M) (Iic j)] (separate base) := by
  apply measurable_iff_comap_le.mpr
  conv_lhs => simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  apply measurable_iff_comap_le.mp
  have hp : Measurable[field M (Iic j),_] (pad base id (Iic i)) := by
    apply measurable_iff_comap_le.mpr
    change observed _ ≤ _
    rw [pad_field,image_id]
    exact iSup_le fun k => iSup_le fun hk => le_localField (coordinate M) (show k ∈ Iic j from le_trans (show k ≤ i from hk) (show i ≤ j from hi))
  have hq : Measurable[field unitInterval (segment j),_] (pad (0 : unitInterval) id (segment i)) := by
    apply measurable_iff_comap_le.mpr
    change observed _ ≤ _
    rw [pad_field,image_id]
    exact iSup_le fun k => iSup_le fun hk => le_localField (coordinate unitInterval) (show k ∈ segment j from le_trans (show zeroSupport k ≤ i from hk) (show i ≤ j from hi))
  let _ := field M (Iic j)
  let _ := field unitInterval (segment j)
  exact (hp.comp measurable_fst).prodMk (hq.comp measurable_snd)

theorem separate_grid (base : M) : LocalGrid id (separate (d := d) base) := by
  intro j
  have hh : Measurable[field (Pack d M) (Iic j),_] (fun z : Cell (Face d) (Pack d M) => z j) :=
    measurable_iff_comap_le.mpr (le_localField (coordinate (Pack d M)) (mem_Iic.mpr le_rfl))
  exact (hh.comp (separate_local base j)).mono (sup_le_sup_left
    (MeasurableSpace.comap_mono (Graph.Hierarchy.field_le _ _)) _) le_rfl

def each {J : Type} (o : M → X) (z : J → M) := o ∘ z

theorem each_meas {J : Type} {o : M → X} (ho : Measurable o) :
    Measurable (each (J := J) o) := Measurable.of_eval fun _ => ho.comp (measurable_pi_apply _)

theorem each_field {J : Type} {o : M → X} (ho : Measurable o) (S : Set J) :
    Measurable[field M S,field X S] (each o) := by
  apply measurable_iff_comap_le.mpr
  conv_lhs => simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  exact (ho.comp (show Measurable[field M S] (fun z : J → M => z i) from
    measurable_iff_comap_le.mpr (le_localField (coordinate M) hi))).comap_le

end Szemeredi.Seeds.Grid
