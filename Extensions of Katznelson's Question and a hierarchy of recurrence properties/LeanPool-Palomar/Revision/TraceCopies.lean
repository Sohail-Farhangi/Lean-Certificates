module
public import Revision.Rigid
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-! Shadow an arbitrarily long string by repetitions of a single block. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open UniformSpace SetRel Dynamics
open scoped Uniformity
variable {X : Type} [UniformSpace X] {T : X → X}

theorem keep_copies (h : Rigid T) {V : SetRel X X} (hv : V ∈ 𝓤 X) (k : ℕ) :
    ∃ n > 0, ∀ x, ∀ i < k, (x,T^[n*i] x) ∈ V := by
  obtain ⟨n,hn,hr⟩ := h
  have hh (l : ℕ) (U : SetRel X X) (hu : U ∈ 𝓤 X) :
      ∀ᶠ j in atTop, ∀ x, (x,T^[n j*l] x) ∈ U := by
    induction l generalizing U with
    | zero =>
      filter_upwards with _ x
      simpa only [mul_zero,Function.iterate_zero_apply] using refl_mem_uniformity (x:=x) hu
    | succ l ih =>
      obtain ⟨W,hw,hs⟩ := comp_mem_uniformity_sets hu
      filter_upwards [ih W hw,hr W hw] with j hj h' x
      rw [Nat.mul_succ,add_comm,Function.iterate_add_apply]
      exact hs (mem_comp.mpr ⟨_,hj x,h' _⟩)
  have hh' : ∀ᶠ j in atTop, ∀ i ∈ Finset.range k, ∀ x, (x,T^[n j*i] x) ∈ V :=
    by rw [eventually_all_finset]; exact fun i _ => hh i V hv
  obtain ⟨j,hj,hj'⟩ := ((hn.eventually (eventually_gt_atTop 0)).and hh').exists
  exact ⟨n j,hj,fun x i hi => hj' i (mem_range.mpr hi) x⟩

omit [UniformSpace X] in
theorem copy_entourage {U V : SetRel X X} [V.IsSymm]
    (hs : (V ○ V) ○ (V ○ V) ⊆ U) {n k : ℕ} (hn : 0 < n)
    (hh : ∀ x, ∀ i < k, (x,T^[n*i] x) ∈ V) :
    dynEntourage T (V ○ V) n ⊆ dynEntourage T U (n*k) := by
  rintro ⟨x,y⟩ ha
  refine mem_dynEntourage.mpr fun j hj => ?_
  have hi := mem_dynEntourage.mp ha _ (Nat.mod_lt j hn)
  have hk : j/n < k := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [mul_comm])
  have he (z : X) : (T^[j%n] z,T^[j] z) ∈ V := by
    have h := hh (T^[j%n] z) _ hk
    rwa [← Function.iterate_add_apply,add_comm,Nat.mod_add_div] at h
  obtain ⟨z,h₁,h₂⟩ := mem_comp.mp hi
  exact hs (mem_comp.mpr ⟨z,mem_comp.mpr ⟨_,V.symm (he x),h₁⟩,
    mem_comp.mpr ⟨_,h₂,he y⟩⟩)

end Katznelson.ZeroCase
end
