module

public import Szemeredi.MomentsDelete

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy Motion)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {J X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν ω β : ProbabilityMeasure (Cell J X)}
  {D : FaceAction S J X} {q : Ultrafilter S}


attribute [local instance] Ultrafilter.mul
open Sections (block Local)
open Szemeredi.Graph (field_le)
variable [Countable J] [PartialOrder J] [DecidableEq J] [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [StandardBorelSpace X] [Nonempty X]
    {I : Type} [Fintype I] {K : I → Set J} {H : Cell J X → ℝ} {A B : Finset J}


/-! ## Conditional expectations and stationarity, with implicit finite seeds

The reference and witness are defined on the same coordinate space. Their
joint laws may be singular. The integral representation need only be finite
at each step and is reselected after deleting a maximal node. -/

def SameOn (ρ ω : ProbabilityMeasure (Cell J X)) (K : I → Set J) : Prop :=
  ∀ i A, MeasurableSet[field X (K i)] A →
    (ω : Measure (Cell J X)) A = (ρ : Measure (Cell J X)) A

def Stationary (D : FaceAction S J X) (q : Ultrafilter S)
    (ρ : ProbabilityMeasure (Cell J X)) (H : Cell J X → ℝ) : Prop :=
  ∀ᵐ z ∂measureGraph D q ρ, H z.1 = H z.2

structure Assumptions (D : FaceAction S J X) (q : Ultrafilter S)
    (ρ ν : ProbabilityMeasure (Cell J X)) (K : I → Set J) : Prop where
  idem : q * q = q
  lower : ∀ i, IsLowerSet (K i)
  proper : D.consistent ρ
  consistent : D.consistent ν
  starts : Hierarchy ρ ν
  ref : Hierarchy ρ (outputs D q ρ)
  wit : Hierarchy ρ (outputs D q ν)
  refLaw : SameOn ρ (outputs D q ρ) K
  witLaw : SameOn ρ (outputs D q ν) K

def Conditional (ρ : ProbabilityMeasure (Cell J X)) (A : Finset J) (H F : Cell J X → ℝ) : Prop :=
  (ρ : Measure (Cell J X))[H | field X (A : Set J)] =ᵐ[(ρ : Measure _)] F

inductive Reduced (D : FaceAction S J X) (q : Ultrafilter S)
    (ρ ν : ProbabilityMeasure (Cell J X)) (K : I → Set J) (H : Cell J X → ℝ) (A : Finset J) :
    Prop where
  | witness {T : Type} [MeasurableSpace T] [CountablyGenerated T]
    {τ : Measure T} [IsProbabilityMeasure τ] {f : I → Cell J X × T → ℝ}
    (locality : Local (keep A K) f)
    (ref : Stationary D q ρ (block τ f))
    (wit : Stationary D q ν (block τ f))
    (rc : Conditional ρ A H (block τ f))
    (wc : Conditional ν A H (block τ f)) : Reduced D q ρ ν K H A

set_option maxHeartbeats 2300000 in
theorem Reduced.erase (ha : Assumptions D q ρ ν K)
    (h : Reduced D q ρ ν K H A)
    (hl : IsLowerSet (A : Set J)) (j : A) (hj : IsMax j)
    (hfree : FreeOn ν j.val) :
    Reduced D q ρ ν K H (A.erase j.val) := by
  cases h with
  | @witness T _ _ τ _ f hf sr sw cr cw =>
    let b := Classical.choice (inferInstance : Nonempty X)
    have href := hierarchy_cut ha.ref hl
    have hwit := hierarchy_cut ha.wit hl
    have hi := maximal_independent href hj
    have hi' := free_maximal (FreeOn.cut (j := j) hfree hl) hj
    obtain ⟨p, hp, hr⟩ := parent_record href j
    have hr' := hr.transfer (hierarchy_cut ha.starts hl) hp
    have ho := hr.transfer href hp
    have ho' := hr.transfer hwit hp
    have hd := cut_consistent ha.proper A
    have hd' := cut_consistent ha.consistent A
    have hz := cut_graph (D := D) (q := q) (ρ := ρ) A
    have hw := cut_graph (D := D) (q := q) (ρ := ν) A
    have hu := cut_out (D := D) (q := q) (ρ := ρ) A
    have hv := cut_out (D := D) (q := q) (ρ := ν) A
    have hb := stable_from_records hd hz hp hr (hu.quasiMeasurePreserving.ae ho)
    obtain ⟨s, hs, hk⟩ := sample_over (D.marg j.val : Measure X) hp
    have hcf := compress_local b hf
    have hcl := kept_lower A ha.lower
    have hsr : ∀ᵐ z ∂measureGraph D q ρ,
        block τ (compress A b f) (cut A z.1) = block τ (compress A b f) (cut A z.2) := by
      simp_rw [compress_block b hf]
      exact sr
    have hsw : ∀ᵐ z ∂measureGraph D q ν,
        block τ (compress A b f) (cut A z.1) = block τ (compress A b f) (cut A z.2) := by
      simp_rw [compress_block b hf]
      exact sw
    refine Reduced.witness (τ := (volume : Measure unitInterval).prod τ)
      (lift_local (refreshed_local hs hcf hcl)) ?_ ?_ ?_ ?_
    · exact active_step hd hz hj ha.idem hd hz hu href hcl (kept_agree A ha.refLaw)
        hi hp hr hr ho hb hs hk hcf hsr hsr
    · exact active_step hd hz hj ha.idem hd' hw hv hwit hcl (kept_agree A ha.witLaw)
        hi' hp hr hr' ho' hb hs hk hcf hsr hsw
    · exact lift_conditional ha.proper hi hp hr hs hk hf cr
    · exact lift_conditional ha.consistent hi' hp hr' hs hk hf cw

end Szemeredi.Moments.Grid
