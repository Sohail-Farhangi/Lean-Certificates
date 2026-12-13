module

public import Szemeredi.MixedDefs
public import Szemeredi.Orbit
public import Mathlib.Tactic.Positivity

/-! # Invariant orbit laws force a lower bound on common translates -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi
variable {G : Type*} [Group G]

def HasOrbitLaw (c : G → ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure (Orbit c), ∀ a, MeasurePreserving (rot c a) (μ : Measure (Orbit c)) μ

def above (c : G → ℝ) (b : ℝ) : Set G := {g | b < c g}

def window (c : G → ℝ) (F : Finset G) (t : ℝ) : Set (Orbit c) :=
  {y | ∀ f ∈ F, t ≤ y.val f}

theorem closed_window (c : G → ℝ) (F : Finset G) (t : ℝ) : IsClosed (window c F t) := by
  simp only [window, ofPred_forall]
  exact isClosed_biInter fun f _ => isClosed_le continuous_const
    ((continuous_apply f).comp continuous_subtype_val)

theorem cover_window {c : G → ℝ} {F L : Finset G} {t : ℝ}
    (h : ∀ g, ∃ a ∈ L, a * g ∈ common (above c t) F) :
    (⋃ a ∈ L, rot c a ⁻¹' window c F t) = univ := by
  let W := ⋃ a ∈ L, ⋂ f ∈ F, {x : G → ℝ | t ≤ x (f * a)}
  have hw : IsClosed W :=
    isClosed_biUnion_finset fun a _ => isClosed_biInter fun f _ =>
      isClosed_le continuous_const (continuous_apply (f * a))
  have sub : Orbit c ⊆ W := by
    apply closure_minimal _ hw
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,ha,hag⟩ := h g
    refine mem_iUnion₂.mpr ⟨a,ha,mem_iInter₂.mpr ?_⟩
    intro f hf
    change t ≤ c (f * a * g)
    rw [mul_assoc]
    exact le_of_lt (hag f hf)
  apply eq_univ_of_forall
  intro x
  obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (sub x.property)
  exact mem_iUnion₂.mpr ⟨a,ha,fun f hf => mem_iInter₂.mp he f hf⟩

theorem window_compatible (c : G → ℝ) (F : Finset G) {b t : ℝ} (hbt : b < t) :
    Compatible (rot c) (window c F t) (common (above c b) F) := by
  intro x H hH
  let W := ⋂ f ∈ F, ⋂ h ∈ H, {y : G → ℝ | b < y (f * h)}
  have ho : IsOpen W := isOpen_biInter_finset fun f _ => isOpen_biInter_finset fun h _ =>
    isOpen_lt continuous_const (continuous_apply (f * h))
  have hx : x.val ∈ W := mem_iInter₂.mpr fun f hf =>
    mem_iInter₂.mpr fun h hh => hbt.trans_le (hH h hh f hf)
  obtain ⟨_,hy,g,rfl⟩ := mem_closure_iff.mp x.property W ho hx
  refine ⟨g, fun h hh f hf => ?_⟩
  change b < c (f * (h * g))
  rw [← mul_assoc]
  exact mem_iInter₂.mp (mem_iInter₂.mp hy f hf) h hh

def lower (q : ℕ) : ℝ := 1 / (2 : ℝ) ^ (q - 1)

theorem lower_pos (q : ℕ) : 0 < lower q := by
  unfold lower
  positivity

theorem density_common [Countable G] {c : G → ℝ} (hc : HasOrbitLaw c)
    (F : Finset G) {q : ℕ} (hq : 0 < q) {b t : ℝ} (hbt : b < t)
    (h : IPstar q (common (above c t) F)) :
    lower q ≤ dmp (common (above c b) F) := by
  obtain ⟨μ,hi⟩ := hc
  obtain ⟨L,hL,hc⟩ := h.cover hq
  have hm := (closed_window c F t).measurableSet
  refine le_trans ?_ (name_bound (μ : Measure (Orbit c)) (rot c) (rot_one c)
    (rot_mul c) hi hm (window_compatible c F hbt))
  let ν : Measure (Orbit c) := μ
  have hi' (a : G) : ν.real (rot c a ⁻¹' window c F t) = ν.real (window c F t) :=
    (hi a).measureReal_preimage hm.nullMeasurableSet
  unfold lower
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (q - 1))).mpr
  have hu := measureReal_biUnion_finset_le (μ := ν) L (fun a => rot c a ⁻¹' window c F t)
  rw [cover_window hc, probReal_univ] at hu
  simp only [hi', Finset.sum_const, nsmul_eq_mul] at hu
  rw [mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) measureReal_nonneg)

end Szemeredi
