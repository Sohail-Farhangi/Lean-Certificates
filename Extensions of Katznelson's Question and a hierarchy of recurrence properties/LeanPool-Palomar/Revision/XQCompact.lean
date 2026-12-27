module
public import Revision.XQPullback
public import Revision.YBHit

/-! A purely compact-group sufficient condition for the jointly intersective corollary, no structure or equidistribution hypotheses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

open Lifting.Averaging.Positive
def CompactTest (F : List Pol) :=
  ∀ {G : Type} [TopologicalSpace G] [Group G] [T2Space G] [CompactSpace G] [Right G],
    Tower G → ∀ t : G, (∀ g, Commute t g) → DenseRange (fun n : ℤ => t^n) →
     ∀ U : Set G, IsOpen U → 1 ∈ U → ∃ a : ℤ, ∀ p ∈ F, t^(p.eval a) ∈ U

variable {F : List Pol}
theorem hit_of_compact (h : JointRoot F) (hc : CompactTest F) : Hit F := by
  intro X _ _ _ T hm hd U ho hu
  let := metrizableSpaceMetric X
  have : Fact (Distal T) := ⟨hd⟩
  obtain ⟨x,hx⟩ := hu
  have hn := near_open hm ho
  obtain ⟨k,hk⟩ := approx hm x hn (fun y he => whole_near U _ (near_self hx) y he)
  let A := layer hm k
  have := separated A hm
  have := A.haus hm
  let f := QuotientGroup.mk' (invisible A)
  let t := f (step T 1)
  have hz (g : Seen A) : Commute t g := by
    obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective (invisible A) g
    exact (central p 1).symm.map f
  have hp (n : ℤ) : t^n = f (step T n) := by rw [← power_step n, map_zpow]
  have hr : DenseRange (fun n : ℤ => t^n) := by
    have hf : Continuous f := QuotientGroup.continuous_mk
    rw [funext hp]
    exact (QuotientGroup.mk'_surjective (invisible A)).denseRange.comp (dense_step T) hf

  let W := (A.send '' (nearSet T U)ᶜ)ᶜ
  have hw : IsOpen W := (hn.isClosed_compl.isCompact.image A.cont).isClosed.isOpen_compl
  have he : A.send x ∈ W := by
    rintro ⟨y,hy,e⟩
    exact hy (hk y ((A.same _ _).mp e.symm))
  obtain ⟨a,ha⟩ := hc (observed hm k) t hz hr _ (hw.preimage (watches A x))
    (show watching A x 1 ∈ W from he)
  apply pullback_hit hm h ho x a
  intro p h'
  rcases List.mem_cons.mp h' with rfl | h'
  · simpa [T.zero] using (near_self hx : x ∈ nearSet T U)
  have he' := ha p h'
  rw [hp] at he'
  exact Classical.byContradiction fun hn' => he' ⟨_,hn',rfl⟩


end Katznelson.Progression
end
