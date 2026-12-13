module
public import Szemeredi.ArraySlab

/-! # Packaging the marked node and the auxiliary seeds on its lower faces -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform World extended)

variable {d : ℕ} {X : Type} [MeasurableSpace X]

def pad {J I : Type} (base : X) (e : I → J) (C : Set I) (z : J → X) (i : I) : X :=
  if i ∈ C then z (e i) else base

theorem pad_field {J I : Type} (base : X) (e : I → J) (C : Set I) :
    observed (pad base e C) = field X (e '' C) := by
  rw [observed_pi]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases h : i ∈ C
    · simp only [pad,ite_eq_left h]
      exact le_localField (coordinate X) (mem_image_of_mem _ h)
    simp [pad,h,observed]
  · refine iSup_le fun j => iSup_le fun hj => ?_
    obtain ⟨i,hi,rfl⟩ := hj
    refine le_iSup_of_le i ?_
    simp only [pad,ite_eq_left hi]
    exact le_rfl

theorem below_image (s : Fin d → ℕ) (j : Face d) :
    cell s '' Iic j = Iic (cell s j) := by
  apply subset_antisymm
  · rintro _ ⟨i,hi,rfl⟩
    exact cell_mono s hi
  · intro u hu
    have ht := support_mono (show u ≤ cell s j from hu)
    rw [support_cell] at ht
    exact ⟨_,ht,cell_of_le hu⟩

abbrev Pack (d : ℕ) (X : Type) := Cell (Face d) X × Noise d
abbrev Source (d : ℕ) (X : Type) := Full d X × Noise d

def view (base : X) (s : Fin d → ℕ) (z : Source d X) (j : Face d) : Pack d X :=
  (pad base (cell s) (Iic j) z.1,pad 0 (branch s) {v | zeroSupport v ≤ j} z.2)

abbrev info (X : Type) [MeasurableSpace X] (u : Node d) :=
  (slab X id u).prod (slab unitInterval active u)

abbrev exterior (X : Type) [MeasurableSpace X] (u : Node d) :=
  (rest X id u).prod (rest unitInterval active u)

abbrev priorInfo (X : Type) [MeasurableSpace X] (u : Node d) :=
  (past X id u).prod (past unitInterval active u)

theorem view_field (base : X) (s : Fin d → ℕ) (j : Face d) :
    Graph.Lift.obs (view base s) j = info X (cell s j) := by
  let a := pad base (cell s) (Iic j)
  let b := pad (0 : unitInterval) (branch s) {v | zeroSupport v ≤ j}
  have ha : observed a = slab X id (cell s j) := by
    unfold a
    rw [pad_field,below_image]
    rfl
  have hb : observed b = slab unitInterval active (cell s j) := by
    have he : branch s '' {v | zeroSupport v ≤ j} = {u | active u ≤ cell s j} :=
      Set.ext fun u => (active_le_iff s u j).symm
    unfold b
    rw [pad_field,he]
  change observed (fun z : Source d X => (a z.1,b z.2)) = _
  rw [observed_pair]
  change observed (a ∘ Prod.fst) ⊔ observed (b ∘ Prod.snd) = _
  rw [observed,observed,← MeasurableSpace.comap_comp,← MeasurableSpace.comap_comp]
  unfold observed at ha hb
  rw [ha,hb]
  rfl

theorem info_le (X : Type) [MeasurableSpace X] (u : Node d) :
    info X u ≤ (inferInstance : MeasurableSpace (Source d X)) :=
  paired_le (Graph.Hierarchy.field_le _ _) (Graph.Hierarchy.field_le _ _)

theorem view_meas (base : X) (s : Fin d → ℕ) : Measurable (view base s) :=
  Measurable.of_eval fun j => measurable_iff_comap_le.mpr
    ((view_field base s j).le.trans (info_le _ _))

theorem info_mono (X : Type) [MeasurableSpace X] : Monotone (info (d := d) X) :=
  fun _ _ h => sup_le_sup (comap_mono (slab_mono h)) (comap_mono (slab_mono h))

theorem info_exterior (X : Type) [MeasurableSpace X] {u v : Node d}
    (h : ¬ u ≤ v) : info X v ≤ exterior X u :=
  sup_le_sup (comap_mono (slab_rest h)) (comap_mono (slab_rest h))

omit [MeasurableSpace X] in
theorem view_permute (base : X) (s : Fin d → ℕ) (σ : Fin d → Equiv.Perm ℕ)
    (z : Source d X) :
    view base s (z.1 ∘ rename σ,z.2 ∘ rename (evenAt σ)) = view base (fun i => σ i (s i)) z := by
  funext i
  refine Prod.ext (funext fun j => ?_) (funext fun v => ?_)
  · by_cases h : j ∈ Iic i <;> simp [view,pad,rename_cell,h]
  · by_cases h : zeroSupport v ≤ i <;> simp [view,pad,branch_perm,h]

end Szemeredi.Seeds.Grid
