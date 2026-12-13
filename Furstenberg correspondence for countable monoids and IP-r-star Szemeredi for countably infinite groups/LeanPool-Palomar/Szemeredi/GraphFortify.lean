module
public import Szemeredi.GraphFieldAction
public import Szemeredi.GraphHinge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Enlarging the common field by public randomness -/

open MeasurableSpace Seeds
namespace Suffix.Fields

variable {k d a : ℕ} {Ω W : Type} [m : MeasurableSpace Ω] [n : MeasurableSpace W]
    {μ : ProbabilityMeasure (ShiftSpace k)} (P : Fields Ω μ d a)
    (τ : Measure W) [IsProbabilityMeasure τ]

theorem shared (j : Face d) :
    RelativeTo ((P.ρ : Measure Ω).prod τ) ((P.M j).prod n)
      (previous (fun i => (P.M i).prod n) j) (lower (fun i => (P.M i).prod n) j) := by
  apply noise_hierarchy P.le P.mono P.relative (fun _ => le_rfl)
    (fun i => local_keep P.M _ _ (fun _ _ => le_sup_left))
  by_cases hj : j.val = ∅
  · right
    left
    exact iSup_le fun i => iSup_le fun hi => False.elim
      (hi (show j.val ⊆ i.val by rw [hj]; exact Finset.empty_subset _))
  · right
    right
    have he : (∅ : Finset (Fin d)) ≠ Finset.univ := by
      intro h
      exact j.property (le_antisymm (Finset.subset_univ _) (h.symm.le.trans (Finset.empty_subset j.val)))
    let i : Face d := ⟨∅,he⟩
    have h : i < j := lt_of_le_of_ne (Finset.empty_subset j.val) fun e => hj (congrArg Subtype.val e.symm)
    exact le_sup_right.trans (le_localField (fun t => (P.M t).prod n) (show i ∈ Iio j from h))

theorem agree_prod (j : Face d) {A : Set (Ω × W)} (ha : MeasurableSet[(P.M j).prod n] A) :
    ((P.ρ : Measure Ω).prod τ) A = ((P.ω : Measure Ω).prod τ) A := by
  have hm : MeasurableSet A := paired_mono n (P.le j) _ ha
  rw [Measure.prod_apply_symm hm,Measure.prod_apply_symm hm]
  exact lintegral_congr fun w => P.agree j _ (section_meas (P.M j) n w ha)

omit m n in
theorem cg_prod {a : MeasurableSpace Ω} {b : MeasurableSpace W}
    (ha : @CountablyGenerated Ω a) (hb : @CountablyGenerated W b) :
    @CountablyGenerated (Ω × W) (a.prod b) := by
  let : MeasurableSpace Ω := a
  let : MeasurableSpace W := b
  exact inferInstanceAs (CountablyGenerated (Ω × W))

omit m n in
theorem stable_prod {a : MeasurableSpace Ω} {b : MeasurableSpace W} {T : Ω → Ω}
    (h : Measurable[a,a] T) : Measurable[a.prod b,a.prod b] (Prod.map T id) := by
  let : MeasurableSpace Ω := a
  let : MeasurableSpace W := b
  exact h.prodMap measurable_id

def withSeeds [CountablyGenerated W] : Fields (Ω × W) μ d a where
  ρ := ⟨(P.ρ : Measure Ω).prod τ,inferInstance⟩
  ω := ⟨(P.ω : Measure Ω).prod τ,inferInstance⟩
  M j := (P.M j).prod n
  le j := paired_mono _ (P.le j)
  cg j := cg_prod (P.cg j) inferInstance
  mono _ _ h := paired_mono _ (P.mono h)
  relative := P.shared τ
  agree j _ := P.agree_prod τ j
  T g := Prod.map (P.T g) id
  ht z := Prod.ext (P.ht z.1) rfl
  ht' g h z := Prod.ext (P.ht' g h z.1) rfl
  stable g j := stable_prod (P.stable g j)
  ref g := (P.ref g).prod (MeasurePreserving.id _)
  wit g := (P.wit g).prod (MeasurePreserving.id _)
  row i z := P.row i z.1
  readable i := (P.readable i).comp (fst_meas _ _)
  x z := P.x z.1
  mp := P.mp.comp measurePreserving_fst
  diag := (measurePreserving_fst (μ := (P.ω : Measure Ω)) (ν := τ)).quasiMeasurePreserving.ae P.diag
  equiv g i := (measurePreserving_fst (μ := (P.ρ : Measure Ω))
    (ν := τ)).quasiMeasurePreserving.ae (P.equiv g i)

end Suffix.Fields
end Szemeredi.Graph
