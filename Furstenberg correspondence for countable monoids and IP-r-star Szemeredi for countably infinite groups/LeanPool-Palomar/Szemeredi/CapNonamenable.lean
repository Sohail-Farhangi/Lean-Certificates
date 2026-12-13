module

public import Szemeredi.CapDensity
public import Szemeredi.NullIP

/-! # Nonamenability of the group and of the measured rotation action -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BoundedContinuousFunction
namespace Szemeredi.Cap
open Szemeredi.Amenable

attribute [local instance] wordCountable

theorem null_not_syndetic {G : Type*} [Monoid G] [Countable G] [TopologicalSpace G]
    [DiscreteTopology G] (m : LeftMean G) {D : Set G} (hD : dmp D = 0)
    (L : Finset G) (h : ∀ t, ∃ a ∈ L, a*t ∈ D) : False := by
  have hle : (1 : ℝ) ≤ m.M (∑ a ∈ L, tr a (ind D)) := by
    rw [← m.normed]
    apply m.mono
    intro t
    obtain ⟨a,ha,hat⟩ := h t
    rw [sum_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun b => tr b (ind D) t)
      (fun b _ => ind_nonneg D (b*t)) ha)
    rw [tr_apply,ind_apply,indicator_of_mem hat]
    exact le_rfl
  have hzero := (leftMean_le_dmp m D).trans hD.le
  have hle' : m.M (∑ a ∈ L, tr a (ind D)) ≤ 0 := by
    rw [map_sum]
    exact Finset.sum_nonpos fun a _ => (m.left a _).le.trans hzero
  exact one_pos.not_ge (hle.trans hle')

variable [TopologicalSpace F] [DiscreteTopology F]

/-- The finite-products example has a finite covering family and zero density. -/
theorem nonamenable : ¬ Nonempty (LeftMean F) := by
  rintro ⟨m⟩
  obtain ⟨L,_,hL⟩ := NullIP.rank.cover (by decide)
  exact null_not_syndetic m NullIP.zero L hL

/-- A field of means is tested against every bounded real-valued function.
Measurability is with respect to the completed probability space, and the
equivariance identity may have an exceptional null set for each test. -/
structure FieldOfMeans (m : S → Mean F) : Prop where
  measurable : ∀ f, AEStronglyMeasurable (fun x => (m x).M f) sigma
  equivariant : ∀ g f, ∀ᵐ x ∂sigma, (m (act g x)).M f = (m x).M (tr g f)

theorem field_integrable {m : S → Mean F} (h : FieldOfMeans m) (f : F →ᵇ ℝ) :
    Integrable (fun x => (m x).M f) sigma :=
  Integrable.of_bound (h.measurable f) ‖f‖
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (m x).bound f)

def averageField {m : S → Mean F} (h : FieldOfMeans m) : LeftMean F where
  M :=
    { toFun := fun f => ∫ x, (m x).M f ∂sigma
      map_add' := by
        intro f g
        simp only [map_add]
        exact integral_add (field_integrable h f) (field_integrable h g)
      map_smul' := by
        intro a f
        simp only [map_smul,RingHom.id_apply,smul_eq_mul,integral_const_mul] }
  normed := by
    change (∫ x, (m x).M 1 ∂sigma) = 1
    simp only [Mean.normed,integral_const,probReal_univ,one_smul]
  mono := fun f g hfg => integral_mono (field_integrable h f) (field_integrable h g)
    (fun x => (m x).mono _ _ hfg)
  left := by
    intro g f
    change (∫ x, (m x).M (tr g f) ∂sigma) = ∫ x, (m x).M f ∂sigma
    have hm : AEStronglyMeasurable (fun x => (m x).M f) (Measure.map (act g) sigma) := by
      rw [(act_preserved g).map_eq]
      exact h.measurable f
    rw [← integral_congr_ae (h.equivariant g f),← integral_map
      (act_preserved g).measurable.aemeasurable hm,(act_preserved g).map_eq]

theorem action_nonamenable : ¬ ∃ m : S → Mean F, FieldOfMeans m := by
  rintro ⟨m,hm⟩
  exact nonamenable ⟨averageField hm⟩

end Szemeredi.Cap
