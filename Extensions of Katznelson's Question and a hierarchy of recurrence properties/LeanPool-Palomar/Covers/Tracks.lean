module
public import Covers.Fifth
public import Revision.XCTracks
public import Revision.Pointwise
public import Revision.RTheoremC
public import Revision.XRTheoremB

/-! All positive conclusions use exactly the common window of the fifth power. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler ShortCover

open Hull Motion Lifting Drive
variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)

theorem admissible : ∀ Y, ByComponents SkewTower Y → AdmissibleReturns (times C p M) Y := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  exact fun _ => component_transfer (fun _ hy =>
    admissible_of_good (captures C p M) (skew_proposition20_1 C (placed C) hy))

theorem pointwise : LinearPointwise (times C p M) := by
  intro Y τ hY hy R hd y V hv k m N
  have hg := placed C
  obtain ⟨n,hn,hg',hr⟩ := C.proposition20_2 _ hg _ (vectors_distal R m hd) (fun i => y)
  have ht (i : Fin k) : ∀ᶠ j in atTop, R (m i * n j) y ∈ V :=
    ((continuous_apply i).tendsto _ |>.comp hr) hv
  obtain ⟨j,hj,h₁,h₂⟩ := ((inS C p M hn hg').and ((hn.tendsto_atTop.eventually
    (eventually_ge_atTop N)).and (Filter.eventually_all.mpr ht))).exists
  exact ⟨n j,hj,h₁,h₂⟩

theorem joint : JointPointwise (times C p M) := by
  intro ι _ Y _ _ _ T hd y m
  have hg := placed C
  obtain ⟨n,hn,ht,hr⟩ := C.proposition20_2 _ hg _ (tracks_distal T m hd) y
  obtain ⟨N,hN⟩ := eventually_atTop.mp (inS C p M hn ht)
  refine ⟨fun j => n (j+N),hn.comp (strictMono_id.add_const N),
    fun j => hN (j+N) (Nat.le_add_left _ _),fun i => ?_⟩
  exact ((continuous_apply i).tendsto _ |>.comp hr).comp (tendsto_add_atTop_nat N)



end Katznelson.ZeroCase.Clock
end
