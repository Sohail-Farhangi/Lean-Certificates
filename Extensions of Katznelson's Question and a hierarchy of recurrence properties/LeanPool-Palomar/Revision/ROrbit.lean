module
public import Revision.RVisits

/-! Equivariant continuous test profiles lie almost surely on one compact rotation orbit. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


structure Raw (Z : Process) (K : Type) [Group K] [MeasurableSpace K] where
  c : ℤ → Z.Y → K
  meas : ∀ j, Measurable (c j)
  add : ∀ i j z, c (i+j) z = c i (Z.R j z) * c j z

structure Profile (p : Raw Z K) where
  F : Z.Y → K → ℝ
  cont : ∀ z, Continuous (F z)
  meas : ∀ x, Measurable fun z => F z x
  eq : ∀ j z x, F (Z.R j z) x = F z ((p.c j z)⁻¹*x)

namespace Profile
variable {p : Raw Z K} (u : Profile p)

def code (z : Z.Y) (k : K) (i : ℕ) := u.F z (k⁻¹*denseSeq K i)

omit [BorelSpace K] in
theorem cont_code (z : Z.Y) : Continuous (u.code z) :=
  continuous_pi fun _ => (u.cont z).comp (continuous_inv.mul continuous_const)

omit [IsTopologicalGroup K] [BorelSpace K] in
theorem code_meas : Measurable fun z => u.code z 1 :=
  Measurable.of_eval fun i => u.meas ((1:K)⁻¹*denseSeq K i)

omit [BorelSpace K] in
theorem code_eq (z w : Z.Y) (k : K) (h : u.code z k = u.code w 1) :
    ∀ x, u.F z (k⁻¹*x) = u.F w x := by
  apply congrFun (show (fun x => u.F z (k⁻¹*x)) = u.F w from ?_)
  apply (denseRange_denseSeq K).equalizer ((u.cont z).comp (continuous_const.mul continuous_id))
    (u.cont w)
  ext1 n
  simpa only [code,inv_one,one_mul,comp_apply,Pi.mul_apply,id_eq] using! congrFun h n

omit [BorelSpace K] in
theorem orbit (h : Z.Ergodic) :
    ∀ᵐ w ∂Z.μ, ∀ᵐ z ∂Z.μ, u.code z 1 ∈ Set.range (u.code w) := by
  filter_upwards [typical h u.code_meas] with w hw
  filter_upwards [hw] with z hz
  have ht : Set.range (fun j => u.code (Z.R j z) 1) ⊆ Set.range (u.code z) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨p.c j z,by ext1 i; simp [code,u.eq]⟩
  obtain ⟨k,hk⟩ := closure_minimal ht (isCompact_range (u.cont_code z)).isClosed hz
  refine ⟨k⁻¹,?_⟩
  ext1 i
  simp [code,← u.code_eq z w k hk]

end Profile
end Reduction

end Katznelson.Lifting
end
