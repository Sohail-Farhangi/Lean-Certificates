module
public import Revision.Placed

/-! Proposition 20.2. Minimality of the distal test is unnecessary. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open Hull Motion

variable {X : Set Ω} (C : Record X)

def Record.G := closure (Set.range fun i : ℤ => go C.T 1 ^ i)

theorem Record.proposition20_2 (g : Motion X) (hg : g ∈ C.G)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    (R : System Y) (hd : Drive.Distal R) (y : Y) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => go C.T 1 ^ n i) atTop (𝓝 g) ∧
      Tendsto (fun i => R (n i) y) atTop (𝓝 y) := by
  let := metrizableSpaceMetric Y
  have : Fact (Drive.Distal R) := ⟨hd⟩
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  exact simultaneous R C.placed hg y

def Record.S (_C : Record X) := {n : ℕ | 0 < n ∧ ∀ x ∈ X, dist (x n) (x 1) < 1/4}

theorem Record.inS {n : ℕ → ℕ} (hn : StrictMono n)
    (ht : Tendsto (fun i => go C.T 1 ^ n i) atTop (𝓝 (go C.T 1))) :
    ∀ᶠ i in atTop, n i ∈ C.S := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  let f : C(X,Spin) := ⟨fun x => x.val 0,(continuous_apply _).comp continuous_subtype_val⟩
  have hc := ((ContinuousMap.continuous_postcomp f).comp (Motion.emb (Y:=X)).continuous.fst)
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp
    ((hc.tendsto _).comp ht)
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (1/4) (by norm_num),
    hn.tendsto_atTop.eventually (eventually_gt_atTop 0)] with i hi hp
  refine ⟨hp,fun x hx => ?_⟩
  have ha := hi ⟨x,hx⟩
  simp only [Function.comp_apply,go_pow] at ha
  rw [dist_comm] at ha
  change dist (x (0+(n i:ℤ))) (x (0+(1:ℤ))) < _ at ha
  simpa only [zero_add] using ha

end Katznelson.ZeroCase
end
