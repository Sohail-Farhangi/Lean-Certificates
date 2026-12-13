module
public import Szemeredi.Pullback
public import Szemeredi.FreeExamples

/-! # Orbit closure, continuous pattern maps and restriction of ergodicity -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Szemeredi

variable {S : Type*} [Monoid S]

def shiftPoint (B : Set S) (t : S) : S → Bool := fun a => B.boolIndicator (a*t)

/-- On every monoid the hereditary hull is the downward closure of the
ordinary shift orbit closure. -/
theorem hull_iff_subconfiguration {B : Set S} {x : S → Bool} :
    x ∈ hull B ↔ ∃ y ∈ closure (range (shiftPoint B)), ∀ s, x s = true → y s = true := by
  classical
  constructor
  · intro hx
    have ht (F : Finset S) : ∃ t, ∀ s ∈ F, x s = true → shiftPoint B t s = true := by
      obtain ⟨t,ht⟩ := hx (F.filter (fun s => x s = true)) fun _ h => (Finset.mem_filter.mp h).2
      exact ⟨t,fun s hs h => (B.mem_iff_boolIndicator _).mp (ht _ (Finset.mem_filter.mpr ⟨hs,h⟩))⟩
    choose t ht using ht
    let p := Ultrafilter.of (atTop : Filter (Finset S))
    let y := Ultrafilter.extend (shiftPoint B ∘ t) p
    have he : Tendsto (shiftPoint B ∘ t) p (𝓝 y) := by
      have h := (ultrafilter_extend_eq_iff (f := shiftPoint B ∘ t) (b := p)).mp rfl
      rwa [Ultrafilter.coe_map] at h
    refine ⟨y,mem_closure_of_tendsto he (Eventually.of_forall fun _ => mem_range_self _),?_⟩
    intro s hs
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp he s)
    apply tendsto_const_nhds.congr'
    have hF : ∀ᶠ F : Finset S in p, {s} ≤ F :=
      (eventually_ge_atTop {s}).filter_mono (Ultrafilter.of_le _)
    filter_upwards [hF] with F hf
    exact (ht F s (hf (Finset.mem_singleton_self _)) hs).symm
  · rintro ⟨y,hy,h⟩
    apply hereditary _ h
    refine closure_minimal ?_ (hull_closed B) hy
    rintro _ ⟨t,rfl⟩ F hF
    exact ⟨t,fun s hs => (B.mem_iff_boolIndicator _).mpr (hF s hs)⟩

namespace Pattern

def base (B : Set S) (D : Finset S) : Set S := {t | ∀ a ∈ D, a*t ∈ B}

def read (B : Set S) (D : Finset S) (x : hull B) : hull (base B D) := by
  classical
  refine ⟨fun t => (QuotientLaw.cyl B D).boolIndicator (shift B t x),fun F hF => ?_⟩
  obtain ⟨w,hw⟩ := x.prop ((D ×ˢ F).image (fun p => p.1*p.2)) (by
    intro a ha
    obtain ⟨⟨d,s⟩,hds,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hd,hs⟩ := Finset.mem_product.mp hds
    exact ((QuotientLaw.cyl B D).mem_iff_boolIndicator _).mpr (hF s hs) d hd)
  refine ⟨w,fun s hs d hd => ?_⟩
  rw [← mul_assoc]
  exact hw _ (Finset.mem_image.mpr ⟨(d,s),Finset.mem_product.mpr ⟨hd,hs⟩,rfl⟩)

theorem read_cont (B : Set S) (D : Finset S) : Continuous (read B D) := by
  have hc : Continuous ((QuotientLaw.cyl B D).boolIndicator) := by
    exact (continuous_boolIndicator_iff_isClopen _).mpr (QuotientLaw.clopen D)
  exact (continuous_pi fun t => hc.comp (continuous_shift B t)).subtype_mk _

theorem equivariant (B : Set S) (D : Finset S) (s : S) (x : hull B) :
    read B D (shift B s x) = shift (base B D) s (read B D x) := by
  apply Subtype.ext
  funext t
  exact congrArg (QuotientLaw.cyl B D).boolIndicator (shift_mul B t s x).symm

theorem preimage (B : Set S) (D : Finset S) :
    read B D ⁻¹' hit (base B D) = QuotientLaw.cyl B D := by
  ext x
  change (QuotientLaw.cyl B D).boolIndicator (shift B 1 x) = true ↔ _
  rw [shift_one]
  exact ((QuotientLaw.cyl B D).mem_iff_boolIndicator x).symm

end Pattern

theorem compact_laws [Countable S] (B : Set S) :
    IsCompact {μ : ProbabilityMeasure (hull B) | Invariant μ} :=
  (invariant_laws_closed (shift B) (continuous_shift _)).isCompact

/-- A maximizing ergodic law need not be ergodic after restriction along
a homomorphism. Here the homomorphism is the constant-one endomorphism. -/
theorem restriction_not_ergodic [Countable S] {B : Set S}
    (h : 0 < dmp B) (h' : dmp B < 1) :
    ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ JointlyErgodic μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧
      ∃ φ : S →* S, ∃ E : Set (hull B), MeasurableSet E ∧
        (∀ s : S, shift B (φ s) ⁻¹' E = E) ∧
        0 < (μ : Measure (hull B)).real E ∧ (μ : Measure (hull B)).real E < 1 := by
  obtain ⟨μ,hμ,he,her⟩ := attaining B
  exact ⟨μ,hμ,her,he,1,hit B,(hit_clopen B).isClosed.measurableSet,
    fun s => by ext x; simp,h.trans_eq he.symm,he.trans_lt h'⟩

section
local instance : Countable Tree.F := inferInstanceAs (Countable (Quot _))

theorem restriction_example :
    ∃ (B : Set Tree.F) (μ : ProbabilityMeasure (hull B)), Invariant μ ∧ JointlyErgodic μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧
      ∃ φ : Tree.F →* Tree.F, ∃ E : Set (hull B), MeasurableSet E ∧
        (∀ s, shift B (φ s) ⁻¹' E = E) ∧
        0 < (μ : Measure (hull B)).real E ∧ (μ : Measure (hull B)).real E < 1 := by
  obtain ⟨u,_,hd,_⟩ := Tree.tree_example
  exact ⟨Tree.minima u,restriction_not_ergodic (by rw [hd]; norm_num) (by rw [hd]; norm_num)⟩
end

end Szemeredi
