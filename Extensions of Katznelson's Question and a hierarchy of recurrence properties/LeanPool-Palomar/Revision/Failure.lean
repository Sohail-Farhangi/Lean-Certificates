module
public import Revision.Prescribe
public import Revision.TheoremA
public import Revision.Entropy

/-! The strict weakly mixing uniformly rigid entropy-zero witness, all for the very same set. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open Dynamics Paper Revised
variable {X : Set Ω} (C : Record X)

theorem Record.misses : ∃ U, IsOpen U ∧ U.Nonempty ∧ missed (C.T.homeo 1) C.S U := by
  obtain ⟨x,hx⟩ := C.nonempty
  let U := {y : X | dist (y.val 0) (x 0) < 1/4}
  have hu : IsOpen U := isOpen_lt (((continuous_apply 0).comp continuous_subtype_val).dist
    continuous_const) continuous_const
  refine ⟨U,hu,⟨⟨x,hx⟩,by change dist _ _ < _; rw [dist_self]; norm_num⟩,?_⟩
  intro n hn
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨hy,h⟩
  change dist (y.val 0) (x 0) < 1/4 at hy
  change dist (((C.T 1)^[n] y).val 0) (x 0) < 1/4 at h
  rw [C.step] at h
  change dist (y.val (0+(n:ℤ))) (x 0) < 1/4 at h
  rw [zero_add] at h
  have he := C.gap _ y.property
  have hh := hn.2 _ y.property
  have ht := dist_triangle_left (y.val 1) (y.val 0) (y.val n)
  have ht' := dist_triangle_right (y.val n) (y.val 0) (x 0)
  linarith

def Witness (S : Set ℕ) := ∃ (X : Set Ω) (_ : IsClosed X) (_ : X.Nonempty)
    (F : X ≃ₜ X) (μ : ProbabilityMeasure X) (U : Set X),
    Strict F ∧ Rigid F ∧ WeakMix F (μ : Measure X) ∧
    coverEntropy F Set.univ = 0 ∧ IsOpen U ∧ U.Nonempty ∧ missed F S U

theorem Record.witness : Witness C.S := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  have : Nonempty X := C.nonempty.to_subtype
  obtain ⟨μ,hμ⟩ := C.unique.exists
  obtain ⟨U,ho,hn,hm⟩ := C.misses
  exact ⟨X,C.closed,C.nonempty,C.T.homeo 1,μ,U,strict_of_system _ C.minimal C.unique,
    C.rigidity,C.weak hμ,zero_of_rigid (C.T.cont 1) C.rigidity,ho,hn,hm⟩

end Katznelson.ZeroCase
end
