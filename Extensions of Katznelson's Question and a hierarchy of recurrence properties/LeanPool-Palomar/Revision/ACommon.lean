module
public import Revision.AMotion
public import Revision.ATypical

/-! One typical array gives a common rotation up to conjugacy almost everywhere. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z P : Plane} {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ν : Measure K}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
namespace Bundle
variable (p : Bundle Z P ν) (x : P.H)

open Spectral

def rotates (g : K) (w : Pair → Lp ℝ 2 ν) :=
  ∃ k : K, ∀ a, (regular ν).A g ((regular ν).A k (w a)) =
    (regular ν).A k (w (a+b 1))

theorem rotates_closed (g : K) : IsClosed {w : Pair → Lp ℝ 2 ν | rotates g w} := by
  let C := {u : (Pair → Lp ℝ 2 ν) × K | ∀ a, (regular ν).A g ((regular ν).A u.2 (u.1 a)) =
      (regular ν).A u.2 (u.1 (a+b 1))}
  have hc : IsClosed C := by
    have cont (a : Pair) : Continuous (fun u : (Pair → Lp ℝ 2 ν) × K =>
        (regular ν).A u.2 (u.1 a)) :=
      act_cont.comp (continuous_snd.prodMk ((continuous_apply _).comp continuous_fst))
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_eq (((regular ν).A g).continuous.comp (cont a))
      (cont (a+b 1))
  have he : {w : Pair → Lp ℝ 2 ν | rotates g w} = Prod.fst '' C := by
    ext w
    constructor
    · rintro ⟨k,hk⟩; exact ⟨(w,k),hk,rfl⟩
    rintro ⟨⟨u,k⟩,hh,rfl⟩
    exact ⟨k,hh⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem together (he : Z.ergodic) (ha : ∀ᵐ z ∂Z.μ, ∃ g : K, ∀ a,
      (regular ν).A g (p.field x z a) = p.field x z (a+b 1)) :
    ∃ g : K, ∀ᵐ z ∂Z.μ, rotates g (p.field x z) := by
  obtain ⟨z,⟨g,hg⟩,hc,ht⟩ := (ha.and ((p.all_rules x).and (typical he (p.field_m x)))).exists
  refine ⟨g,?_⟩
  filter_upwards [ht] with y hy
  refine closure_minimal ?_ (rotates_closed g) hy
  rintro _ ⟨c,rfl⟩
  refine ⟨(p.c c z)⁻¹,fun a => ?_⟩
  rw [← hc,← hc,hg,add_right_comm]

end Bundle

end Katznelson.Lifting.Averaging
end
