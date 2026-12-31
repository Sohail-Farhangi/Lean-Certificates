module

public import PCoeff.IncidenceMany

/-! # An eventual avoidance principle at the incidence level -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}

variable {P G H : Kernel k} {δ : ℝ}

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {U : ℕ → Set (Space k × Space k)} {N : ℕ}


def SmallEvents (μ ν : Measure (Space k)) (B : Kernel k)
    (U : ℕ → Set (Space k × Space k)) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
    IsOpen (U j) ∧ ∀ᶠ m : ℕ in atTop, (fog μ ν B m).real (U j) ≤ C*(1/2)^j

theorem sieve (hX : Cloud μ X D ε R) (hY : Cloud ν Y D ε R)
    (h : Charged μ ν X B M L n) (hL : 0 < L)
    (hU : SmallEvents μ ν B U) :
    ∃ x ∈ X, ∃ y ∈ Y, B x y = 0 ∧ ∀ᶠ j : ℕ in atTop, (x,y) ∉ U j := by
  obtain ⟨C,hC,hU⟩ := hU
  obtain ⟨N,hN⟩ := eventually_atTop.mp hU
  have ht : Tendsto (fun j : ℕ ↦ C*(1/2)^j*2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C).mul_const 2
  obtain ⟨b,hb,hl⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_lt_nhds hL))).exists
  have hp (j : ℕ) := hN (b+j) (by omega)
  have ha (j) : ∀ᶠ m : ℕ in atTop, (fog μ ν B m).real (U (b+j)) ≤ C*(1/2)^b*(1/2)^j := by
    rw [mul_assoc,← pow_add]
    exact (hp j).2
  obtain ⟨x,hx,y,hy,he,hu⟩ := countable_good (U:=fun j ↦ U (b+j)) hX hY h
    (fun j ↦ (hp j).1) ha (by positivity) hl
  refine ⟨x,hx,y,hy,he,?_⟩
  filter_upwards [eventually_ge_atTop b] with j hj
  simpa [Nat.add_sub_of_le hj] using hu (j-b)

end Incidence

end PMix.Fixed
