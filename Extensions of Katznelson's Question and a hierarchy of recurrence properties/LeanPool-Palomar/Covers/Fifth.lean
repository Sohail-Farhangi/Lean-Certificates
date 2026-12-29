module
public import Revision.UFCaptures
public import Covers.Four

/-! The new window (19.5) is a neighborhood of the fifth power. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler ShortCover

open Hull Motion Lifting

variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)
def times (_C : Record X) (p : C(Spin,Spin)) (M : Margin) :=
  {n : ℕ | 0 < n ∧ ∀ x ∈ X, dist (p (x n)) (p (x 5)) < M.δ/2}

theorem captures [CompactSpace X] :
    Captures (times C p M) (go C.T 1) ((go C.T 1)^5) := by
  let f : C(X,Spin) := ⟨fun x => p (x.val 0),p.continuous.comp
    ((continuous_apply (0:ℤ)).comp continuous_subtype_val)⟩
  have hc := ((ContinuousMap.continuous_postcomp f).comp (Motion.emb (Y:=X)).continuous.fst)
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp (hc.tendsto ((go C.T 1)^5))
  have he := Metric.tendstoUniformly_iff.mp hu (M.δ/2) (half_pos M.dpos)
  refine ⟨_,he,fun n hn h => ⟨hn,fun x hx => ?_⟩⟩
  have ha := h ⟨x,hx⟩
  simp only [Function.comp_apply,go_pow] at ha
  rw [dist_comm] at ha
  change dist (p (x (0+(n:ℤ)))) (p (x (0+((5:ℕ):ℤ)))) < _ at ha
  simpa only [zero_add,Nat.cast_ofNat] using ha


theorem placed : go C.T 1 ^ (5:ℕ) ∈ C.G :=
  subset_closure ⟨((5:ℕ):ℤ),zpow_natCast _ _⟩

theorem inS {n : ℕ → ℕ} (hn : StrictMono n)
    (ht : Tendsto (fun i => go C.T 1 ^ n i) atTop (𝓝 ((go C.T 1)^5))) :
    ∀ᶠ i in atTop, n i ∈ times C p M := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  obtain ⟨U,hU,h⟩ := captures C p M
  exact ((hn.tendsto_atTop.eventually (eventually_gt_atTop 0)).and (ht.eventually hU)).mono
    fun i hi => h (n i) hi.1 hi.2

end Katznelson.ZeroCase.Clock
end
