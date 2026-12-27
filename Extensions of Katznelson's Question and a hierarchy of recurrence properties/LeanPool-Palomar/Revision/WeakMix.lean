module
public import Revision.Oscillation
public import Revision.BackSet
public import Katznelson.Ergodic

/-! Rotation tests and rigidity rule out nontrivial measurable eigenvalues. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


/-- Spectral formulation: an ergodic system with no nontrivial measurable
circle eigenvalue. The equation is required only almost everywhere. -/
def WeakMix {Y : Type} [MeasurableSpace Y] (T : Y → Y) (μ : Measure Y) :=
  Ergodic T μ ∧ ∀ (f : Y → Torus), Measurable f → ∀ α : Torus,
    (∀ᵐ x ∂μ, f (T x) = f x + α) → α = 0

variable {X : Set Ω} (C : Record X)

theorem Record.step (n : ℕ) (x : X) : (C.T 1)^[n] x = C.T n x := by
  induction n with
  | zero => simp [C.T.zero]
  | succ k ih => rw [Function.iterate_succ_apply',ih,← C.T.add,Nat.cast_succ,add_comm]

theorem Record.no_circle {μ : ProbabilityMeasure X} (hμ : C.T.InvariantLaw μ)
    (f : X → Torus) (hf : Measurable f) (α : Torus)
    (h : ∀ᵐ x ∂(μ : Measure X), f (C.T 1 x) = f x + α) : α = 0 := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  by_contra hne
  have he := norm_pos_iff.mpr hne
  obtain ⟨A,hA,hp,hsmall⟩ := some_arc (μ:=(μ : Measure X)) hf (half_pos he)
  obtain ⟨V,hV,hret⟩ := back_set hA hp
  obtain ⟨δ,hd,hclose⟩ := entourage C hV
  obtain ⟨j,hj⟩ := (err_small.comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds (lt_min hd (half_pos he))) |>.exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (show err (j+1) < min δ (‖α‖/2) from hj)
  obtain ⟨d,hD,hα⟩ := C.simple j α
  have hlate := C.late _ d hD
  have h0 := hret _ ((hμ 1).iterate (d-1)) (fun x => by
    apply hclose
    intro i
    rw [C.step,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    exact ((C.coord _ d hD x i).trans h₁).le)
  obtain ⟨x,⟨hx,hy⟩,hx'⟩ := extract_ae h0 (phase_iterate (hμ 1) h (d-1))
  have hy' := hsmall ((C.T 1)^[d-1] x) hy x hx
  rw [hx',dist_eq_norm,add_sub_cancel_left] at hy'
  have hx'' := norm_sub_le (d • α) ((d-1) • α)
  have heq : d • α - (d-1) • α = α := by
    rw [sub_eq_iff_eq_add,add_comm,← succ_nsmul,show d-1+1 = d by omega]
  rw [heq] at hx''
  linarith

theorem Record.weak {μ : ProbabilityMeasure X} (hμ : C.T.InvariantLaw μ) :
    WeakMix (C.T 1) (μ : Measure X) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  have : Nonempty X := C.nonempty.to_subtype
  obtain ⟨ν,hν⟩ := C.T.ergodic_exists
  have h : μ = ν := C.unique.unique hμ hν.1
  exact ⟨by rw [h]; exact hν.generator,C.no_circle hμ⟩

end Katznelson.ZeroCase
end
