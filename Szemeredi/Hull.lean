module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Hereditary right-translate hulls of subsets of monoids -/

@[expose] public section
noncomputable section
open Set MeasureTheory TopologicalSpace
namespace Szemeredi
variable {S : Type*} [Monoid S]

/-- Every finite positive pattern has a common right translate inside B. -/
def hull (B : Set S) : Set (S → Bool) :=
  {x | ∀ F : Finset S, (∀ a ∈ F, x a = true) → ∃ t, ∀ a ∈ F, a * t ∈ B}

theorem hull_closed (B : Set S) : IsClosed (hull B) := by
  let I := {F : Finset S // ¬ ∃ t, ∀ a ∈ F, a * t ∈ B}
  have h : hull B = ⋂ F : I, (⋂ a ∈ F.val, {x : S → Bool | x a = true})ᶜ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · exact fun hx F hf => F.property (hx F.val hf)
    · intro hx F hf
      by_contra hbad
      exact hx ⟨F, hbad⟩ hf
  rw [h]
  exact isClosed_iInter fun _ => (isClopen_biInter_finset fun a _ =>
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply a)).isOpen.isClosed_compl

instance hullCompact (B : Set S) : CompactSpace (hull B) :=
  isCompact_iff_compactSpace.mp (hull_closed B).isCompact

theorem hull_mono {B D : Set S} (h : B ⊆ D) : hull B ⊆ hull D := by
  intro x hx F hF
  obtain ⟨t,ht⟩ := hx F hF
  exact ⟨t, fun a ha => h (ht a ha)⟩

theorem hereditary {B : Set S} {x y : S → Bool} (hx : x ∈ hull B)
    (h : ∀ a, y a = true → x a = true) : y ∈ hull B :=
  fun F hF => hx F fun a ha => h a (hF a ha)

def emptyPoint (B : Set S) : hull B :=
  ⟨fun _ => false, fun _ hf => ⟨1, fun a ha => by cases hf a ha⟩⟩

/-- Right multiplication on the coordinates induces a left action. -/
def shift (B : Set S) (s : S) (x : hull B) : hull B :=
  ⟨fun t => x.val (t * s), by
    classical
    intro F hf
    obtain ⟨u,hu⟩ := x.property (F.image (· * s)) (by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact hf a ha)
    refine ⟨s * u, fun a ha => ?_⟩
    rw [← mul_assoc]
    exact hu _ (Finset.mem_image_of_mem _ ha)⟩

@[simp] theorem shift_one (B : Set S) (x : hull B) : shift B 1 x = x := by
  apply Subtype.ext
  funext t
  exact congrArg x.val (mul_one t)

theorem shift_mul (B : Set S) (s t : S) (x : hull B) :
    shift B (s * t) x = shift B s (shift B t x) := by
  apply Subtype.ext
  funext a
  exact congrArg x.val (mul_assoc a s t).symm

theorem continuous_shift (B : Set S) (s : S) : Continuous (shift B s) :=
  (continuous_pi fun t => (continuous_apply (t * s)).comp
    (continuous_subtype_val (p := fun x => x ∈ hull B))).subtype_mk _

def hit (B : Set S) : Set (hull B) := {x | x.val 1 = true}

theorem hit_clopen (B : Set S) : IsClopen (hit B) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply 1).comp continuous_subtype_val)

def Invariant {B : Set S} (μ : ProbabilityMeasure (hull B)) : Prop :=
  ∀ s, MeasurePreserving (shift B s) (μ : Measure (hull B)) μ

def densityValues (B : Set S) : Set ℝ :=
  {d | ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ (μ : Measure (hull B)).real (hit B) = d}

/-- Measure-preserving density. The supremum is attained by an ergodic law. -/
def dmp (B : Set S) : ℝ := sSup (densityValues B)

variable [Countable S]

theorem invariant_nonempty (B : Set S) : ∃ μ : ProbabilityMeasure (hull B), Invariant μ := by
  refine ⟨⟨Measure.dirac (emptyPoint B), inferInstance⟩, fun s =>
    ⟨(continuous_shift B s).measurable, ?_⟩⟩
  change Measure.map _ (Measure.dirac _) = Measure.dirac _
  rw [Measure.map_dirac]
  rfl

theorem values_nonempty (B : Set S) : (densityValues B).Nonempty := by
  obtain ⟨μ,hμ⟩ := invariant_nonempty B
  exact ⟨_,μ,hμ,rfl⟩

omit [Countable S] in
theorem values_bounded (B : Set S) : ∀ d ∈ densityValues B, d ≤ 1 := by
  rintro _ ⟨μ,_,rfl⟩
  exact measureReal_le_one

omit [Countable S] in
theorem le_dmp {B : Set S} (μ : ProbabilityMeasure (hull B)) (h : Invariant μ) :
    (μ : Measure (hull B)).real (hit B) ≤ dmp B :=
  le_csSup ⟨1, fun d hd => values_bounded B d hd⟩ ⟨μ,h,rfl⟩

theorem dmp_le_one (B : Set S) : dmp B ≤ 1 :=
  csSup_le (values_nonempty B) (values_bounded B)

theorem dmp_nonneg (B : Set S) : 0 ≤ dmp B := by
  obtain ⟨μ,h⟩ := invariant_nonempty B
  exact measureReal_nonneg.trans (le_dmp μ h)

theorem marginal {B : Set S} {μ : ProbabilityMeasure (hull B)} (h : Invariant μ) (s : S) :
    (μ : Measure (hull B)).real {x : hull B | x.val s = true} = (μ : Measure (hull B)).real (hit B) := by
  have he : shift B s ⁻¹' hit B = {x : hull B | x.val s = true} := by
    ext x
    change x.val (1 * s) = true ↔ _
    rw [one_mul]
    rfl
  rw [← he]
  exact (h s).measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet

end Szemeredi
