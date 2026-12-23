module
public import Witness.Motion
/-! A bijective measurable piecewise translation of a probability
action preserves measure. Applied to tower motion, with no passage
to an unspecified mod-zero transformation. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X]

instance : Countable ZZ := inferInstanceAs (Countable ℤ)

theorem full_group (R : Dyn X) (σ : X → ZZ)
    (hm : ∀ g, MeasurableSet {x | σ x = g})
    (hf : Function.Bijective (fun x => R.act (σ x) x)) :
    MeasurePreserving (fun x => R.act (σ x) x) R.measure R.measure := by
  let F := fun x => R.act (σ x) x
  let D (A : Set X) (g : ZZ) := {x | σ x = g} ∩ R.act g ⁻¹' A
  have hd (A : Set X) : F ⁻¹' A = ⋃ g, D A g := by
    ext x
    simp [F,D]
  have he (A : Set X) (ha : MeasurableSet A) (g : ZZ) : MeasurableSet (D A g) :=
    (hm g).inter (ha.preimage (R.preserves g).measurable)
  have hF : Measurable F := fun A ha => by rw [hd]; exact MeasurableSet.iUnion (he A ha)
  refine ⟨hF,Measure.ext fun A ha => ?_⟩
  let E (g : ZZ) := R.act g⁻¹ ⁻¹' D A g
  have he' (g : ZZ) : MeasurableSet (E g) := (he A ha g).preimage (R.preserves _).measurable
  have re (g : ZZ) {y : X} (h : y ∈ E g) : F (R.act g⁻¹ y) = y := by
    change σ (R.act g⁻¹ y) = g ∧ _ at h
    unfold F
    rw [h.1]
    simpa using undo R g⁻¹ y

  have hU : A = ⋃ g, E g := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := hf.2 y
      refine ⟨σ x,?_⟩
      change R.act (σ x)⁻¹ (R.act (σ x) x) ∈ D A (σ x)
      rw [undo]
      exact ⟨rfl,hy⟩
    · rintro ⟨g,hg⟩
      have h : R.act g (R.act g⁻¹ y) ∈ A := hg.2
      simpa [show R.act g (R.act g⁻¹ y) = y by simpa using undo R g⁻¹ y] using h
  have hD : Pairwise (Function.onFun Disjoint (D A)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (hi.1.symm.trans hj.1)
  have hE : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hi hj
    have eq := hf.1 ((re i hi).trans (re j hj).symm)
    exact disjoint_left.mp (hD hij) (show R.act i⁻¹ y ∈ D A i from hi)
      (eq.symm ▸ (show R.act j⁻¹ y ∈ D A j from hj))
  change R.measure.map F A = _
  rw [Measure.map_apply hF ha,hd,measure_iUnion hD (he A ha)]
  conv_rhs => rw [hU,measure_iUnion hE he']
  exact tsum_congr fun g => ((R.preserves g⁻¹).measure_preimage
    (he A ha g).nullMeasurableSet).symm
end Witness
