module
public import Szemeredi.ArrayPanel

/-! # Local rule reproducing the reference coupling at one distinguished copy -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Lift

variable {d : ℕ} {X M Ω : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace Ω]

def unpad (z : Cell (Face d) (Pack d M)) : Pack d M :=
  (diagonal z,fun u => (z (zeroSupport u)).2 u)

theorem unpad_meas : Measurable (unpad (d := d) (M := M)) :=
  diagonal_meas.prodMk (Measurable.of_eval fun _ => (measurable_pi_apply _).comp
    (measurable_snd.comp (measurable_pi_apply _)))

omit [MeasurableSpace M] in
theorem unpad_eq (base : M) (z : Pack d M) : unpad (separate base z) = z := by
  refine Prod.ext (diagonal_eq base z) (funext fun u => ?_)
  simp [unpad,separate,pad,segment]

theorem originAt_mp {π : Measure (Full d M)} [IsProbabilityMeasure π]
    {ξ : Measure (Cell (Face d) M)} {s : Fin d → ℕ}
    (h : MeasurePreserving (fun x => x ∘ cell s) π ξ) :
    MeasurePreserving (originAt s) (π.prod (noise (Node d))) (dataLaw d ξ) :=
  h.prod (noise_on (branch_inj _))

abbrev Residual (d : ℕ) := Draws (Face d)
abbrev Trial (d : ℕ) (M : Type) := Cell (Face d) M × Noise d × Residual d
abbrev trialLaw (d : ℕ) (ξ : Measure (Cell (Face d) M)) :=
  ξ.prod ((noise (Node d)).prod (draws (Face d)))

def uses (W : Trial d M → Full d X) : Prop :=
  ∀ u, Measurable[(field M (Iic (zeroSupport u))).prod
    ((field unitInterval (segment (zeroSupport u))).prod (inferInstance : MeasurableSpace (Residual d))),_]
    (fun z => W z u)

theorem uses.grid {W : Trial d M → Full d X} (h : uses W) : LocalGrid zeroSupport W := by
  intro u
  exact (h u).mono (sup_le_sup_left (MeasurableSpace.comap_mono (sup_le_sup_right
    (MeasurableSpace.comap_mono (Graph.Hierarchy.field_le _ _)) _)) _) le_rfl

def onTrial (z : Trial d M) : Pack d M := (z.1,z.2.1)

theorem onTrial_mp (ξ : Measure (Cell (Face d) M)) [IsProbabilityMeasure ξ] :
    MeasurePreserving onTrial (trialLaw d ξ) (dataLaw d ξ) := repeat_mp

theorem produced {Z : Type} [MeasurableSpace Z] {R : Cell (Face d) (Pack d M) × Residual d →
    Cell (Face d) Z} {r : Cell (Face d) Z → Cell (Face d) (Full d X)}
    (hr : ∀ j, Measurable[field Z (Iic j)] (fun z => r z j))
    (hR : LocalGrid id R) (base : M) : uses (flatten ∘ r ∘ feed (separate base) R) := by
  intro u
  let j := zeroSupport u
  have ht := (measurable_pi_apply u).comp ((hr j).comp (hR.subfield j))
  have hP := separate_local base j
  let _ := field (Pack d M) (Iic j)
  let _ := field M (Iic j)
  let _ := field unitInterval (segment j)
  exact measurable_feed hP ht

variable [CountablyGenerated M] [StandardBorelSpace X] [CountablyGenerated X] [Nonempty X]
  {π : Measure (Full d M)} {μ : Measure Ω} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
  {z : Ω → Source d M} {y : Ω → Full d X}
  {ξ : Measure (Cell (Face d) M)} [IsProbabilityMeasure ξ]

attribute [local instance] countable_grid

theorem produce (base : M) (h : Base π) (hz : MeasurePreserving z μ (π.prod (noise _)))
    (hp : MeasurePreserving (fun x => x ∘ cell 0) π ξ)
    (hs : ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
      ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ (∀ w, z (T w) = permute σ (z w)) ∧
        ∀ w, y (T w) = y w ∘ rename (evenAt σ))
    (hy : Measurable y) :
    ∃ W : Trial d M → Full d X, uses W ∧
      MeasurePreserving (fun t => (onTrial t,W t)) (trialLaw d ξ)
        (μ.map fun w => (originAt 0 (z w),y w ∘ branch 0)) := by
  let b := Classical.arbitrary X
  let V := fun (s : Fin d → ℕ) (w : Ω) => panel b (y w ∘ branch s)
  have hv : ∀ s, Measurable (V s) := fun s => (panel_meas b).comp
    (Measurable.of_eval fun i => (measurable_pi_apply (branch s i)).comp hy)
  have ht : ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
      ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ (∀ w, z (T w) = permute σ (z w)) ∧
        ∀ s w, V s (T w) = V (act σ s) w := by
    intro σ hσ
    obtain ⟨T,hT,he,hv'⟩ := hs σ hσ
    refine ⟨T,hT,he,fun s w => ?_⟩
    exact congrArg (panel b) (funext fun i => by simp [hv',branch_perm]; rfl)
  obtain ⟨c,r,hc,hr,he⟩ := residual base h hz ht hv (panel_reads b y)
  obtain ⟨R,hR,hS⟩ := hc.sample
  have h0 := (originAt_mp hp).comp hz
  have h1 : MeasurePreserving (separate base) (dataLaw d ξ) (μ.map (view base 0 ∘ z)) := by
    refine ⟨(separate_grid _).meas,?_⟩
    rw [← h0.map_eq,Measure.map_map (separate_grid _).meas h0.measurable]
    rfl
  have h2 := feed_law h1 hR.meas hS
  have hm : Measurable r := Measurable.of_eval fun i => (hr i).mono
    (Graph.Hierarchy.field_le _ _) le_rfl
  let f := Prod.map (unpad (d := d) (M := M)) (flatten ∘ r)
  have hf : Measurable f := unpad_meas.prodMap (flatten_meas.comp hm)
  let W := flatten ∘ r ∘ feed (separate base) R
  have hu : uses W := produced hr hR base
  refine ⟨W,hu,(onTrial_mp ξ).measurable.prodMk hu.grid.meas,?_⟩
  have ht' := congrArg (fun ν => Measure.map f ν) h2.map_eq
  rw [Measure.map_map hf h2.measurable, Measure.map_map hf (hc.ma.prodMk hc.mb)] at ht'
  have heel : ∀ w, flatten (r (c w)) = y w ∘ branch 0 := by
    intro w
    exact (congrArg flatten (congrFun he.symm w)).trans (flatten_panel _ _)
  simp only [Function.comp_def, f, Prod.map,view_eq,repeatDraw,unpad_eq,heel] at ht'
  exact ht'

end Szemeredi.Seeds.Grid
