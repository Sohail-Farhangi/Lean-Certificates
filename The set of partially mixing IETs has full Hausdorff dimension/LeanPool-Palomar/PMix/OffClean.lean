module

public import PMix.OffLaw

/-! # The exchange is continuous almost everywhere for each old coordinate -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}

variable {L : ProbabilityMeasure Picture}
    {π : A.chain.Channel → ProbabilityMeasure (Book (n+2))}

set_option synthInstance.maxSize 4096

open PMix.Reversal.Strip
variable {M : Fin (n+2)} {s a s' a' : ℕ} {α β : ℝ} {E B B' : Set ℝ}

open Depth Screen


theorem exchange_clean {d : ℕ} {x : Row d} (σ : Equiv.Perm (Fin d)) (hx : Normalized x) :
    ∀ᵐ t ∂μ, ContinuousAt (exchange σ x) t := by
  have : NullSingletonClass μ := by unfold μ; infer_instance
  have hn : ∀ᵐ t ∂μ, ∀ i, t ≠ cut 1 x i := ae_all_iff.mpr fun i ↦ μ.ae_ne _
  have h : ∀ᵐ t ∂μ, t ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [h,hn] with t ht hne
  rw [← src_cover hx] at ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  unfold ContinuousAt
  rw [exchange_apply σ hx hi]
  refine (tendsto_id.add_const _).congr' ?_
  filter_upwards [Ioo_mem_nhds (hi.1.lt_of_ne (hne i).symm) hi.2] with u hu
  exact (exchange_apply σ hx (i := i) (Ioo_subset_Ico_self hu)).symm

end Admitted
end PMix.Reversal.Atlas
