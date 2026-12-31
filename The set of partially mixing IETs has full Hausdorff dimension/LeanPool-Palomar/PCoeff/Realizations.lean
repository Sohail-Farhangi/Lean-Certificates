module

public import PCoeff.PlanBuild

/-! # Realizing the finite samples from a dominated coding -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}

variable {A} {M : ℕ} {W B ε K : ℝ}

variable {S : ℕ → Site α} (R : Schedule A S p ε W B)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → Space d}
  {z : Ω → Choices S} {s : Set (Space d)}


include R in
theorem realizations (hM : Depth A M) (hK : Allowance A p W B K)
    (ht : Tilt G M p) (q : Tracks A S ε ν X z) :
    ∀ᶠ n : ℕ in atTop, Nonempty
      (Sample ν X M n (enlarge A.C W B) A.H A.U K p (ε*(2*M))) := by
  filter_upwards [hM.small,tendsto_natCast_atTop_atTop.eventually_gt_atTop (2*W)] with n hd hn
  have h₁ : W < (n:ℝ)/2 := by linarith
  let k := 2*M*n
  have hl : M*n ≤ depth (initial S k) (List.finRange k) := by
    refine le_trans ?_ (steps _ _)
    rw [List.length_finRange]
    exact length_double M n
  refine ⟨(R.plan hM hK ht h₁).toSample (hd _ hl) (name z k)
    (fun u ↦ ⟨restriction S k (z u),rfl⟩) ?_ ?_⟩
  · intro i
    refine (q.cost k i).trans (mul_le_mul_of_nonneg_right ?_ ((sample _).nn _))
    have he : ε*(k:ℝ) = ε*(2*M)*n := by unfold k; push_cast; ring
    rw [he]
    exact le_mul_of_one_le_left (exp_pos _).le hK.big
  intro i u hu
  have he : restriction S k (z u) = i := hu
  subst i
  exact q.reads u k

end Charts

end Radial

end PMix.Fixed
