module

public import Szemeredi.CapApprox
public import Szemeredi.CapNonamenable
public import Szemeredi.CapNormal

/-!
# Spherical caps traced by rotations of the rank-two free group

The generators are specified in Cartesian coordinates in the conclusion
below, with tuples stored in z,x,y order. Surface area is normalized using
the direction of a uniformly distributed point of the solid unit ball.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi.Cap
open Szemeredi.Amenable

attribute [local instance] wordCountable

theorem irrational_ratio : Irrational (gamma / Real.pi) := by
  rintro ⟨r,hr⟩
  apply irrational_angle
  refine ⟨r / 2,?_⟩
  push_cast
  rw [hr]
  ring

def name (c : ℝ) (x : S) : hull (B c) :=
  ⟨fun g => (cap c).boolIndicator (act g x),
    fun L h => compatible c x L (fun g hg => ((cap c).mem_iff_boolIndicator _).mpr (h g hg))⟩

theorem name_measurable (c : ℝ) : Measurable (name c) :=
  (Measurable.of_eval fun g =>
    (bool_meas (cap_open c).measurableSet).comp (act_preserved g).measurable).subtype_mk

theorem name_equivariant (c : ℝ) (g : F) (x : S) :
    name c (act g x) = shift (B c) g (name c x) :=
  Subtype.ext (funext fun a => congrArg (cap c).boolIndicator (act_mul a g x).symm)

def nameLaw (c : ℝ) : ProbabilityMeasure (hull (B c)) :=
  sigma.toProbabilityMeasure.map (name c)

theorem name_preserved (c : ℝ) :
    MeasurePreserving (name c) sigma (nameLaw c : Measure (hull (B c))) :=
  ⟨name_measurable c,rfl⟩

theorem name_invariant (c : ℝ) : Invariant (nameLaw c) :=
  fun g => (name_preserved c).of_semiconj (act_preserved g) (name_equivariant c g)
    (continuous_shift _ _).measurable

theorem name_mass (c : ℝ) :
    (nameLaw c : Measure (hull (B c))).real (hit (B c)) = sigma.real (cap c) := by
  have he : name c ⁻¹' hit (B c) = cap c := by
    ext x
    change (cap c).boolIndicator (act 1 x) = true ↔ x ∈ cap c
    rw [act_one]
    exact ((cap c).mem_iff_boolIndicator x).symm
  rw [← (name_preserved c).measureReal_preimage
    (hit_clopen _).isClosed.measurableSet.nullMeasurableSet,he]

local instance discreteSpace : TopologicalSpace F := ⊥
local instance discrete : DiscreteTopology F := ⟨rfl⟩

/-- The rotation representation is faithful with dense image. Neither
the group nor its action with normalized area admits the corresponding
invariant mean or measurable equivariant field of means. -/
theorem rotation_example :
    (∀ x y z : ℝ, rho (FreeGroup.of 0) (z,x,y) = (4/5*y+3/5*z,x,3/5*y-4/5*z)) ∧
    (∀ x y z : ℝ, rho (FreeGroup.of 1) (z,x,y) = (z,3/5*x-4/5*y,4/5*x+3/5*y)) ∧
    Function.Injective rho ∧
    (∀ T : Lin, Proper T ↔ (T : Vec → Vec) ∈ imageClosure) ∧
    IsProbabilityMeasure sigma ∧
    (∀ g, MeasurePreserving (act g) sigma sigma) ∧
    (¬ Nonempty (LeftMean F)) ∧ (¬ ∃ m : S → Mean F, FieldOfMeans m) :=
  ⟨rho_a,rho_b,faithful,proper_iff_closure,sigma_prob,act_preserved,nonamenable,action_nonamenable⟩

/-- Section 2.7.2 and the spherical-cap assertion of the normal-cosets
subsection. The induced law attains the density of the traced set. -/
theorem cap_example {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    dmp (B c) = sigma.real (cap c) ∧
    sigma.real (cap c) = (1-c)/2 ∧
    0 < dmp (B c) ∧
    Invariant (nameLaw c) ∧
    (nameLaw c : Measure (hull (B c))).real (hit (B c)) = dmp (B c) ∧
    ∀ (w : F) (N : Subgroup F) [N.Normal], N ≠ ⊥ → ∃ n ∈ N, w*n ∉ B c := by
  obtain ⟨hm,ha⟩ := density hc hc'
  exact ⟨hm,ha,by rw [hm,ha]; linarith,name_invariant c,(name_mass c).trans hm.symm,
    fun w N _ => no_coset hc w N⟩

end Szemeredi.Cap
