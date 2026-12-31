module

public import PCoeff.ScoreRadial

/-! # Rounding the displacement parameter in the charged neighborhood -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence

variable {X Y E : Set (Space k)} {μ ν : Measure (Space k)} {ε V₀ : ℝ}


theorem rounding (hs : 0 < s) :
    Tendsto (fun u : ℝ ↦ ⌊s/u⌋₊) (𝓝[>] 0) atTop ∧
    Tendsto (fun u : ℝ ↦ ((⌊s/u⌋₊ : ℝ)*u,u)) (𝓝[>] 0) (𝓝 (s,0)) := by
  constructor
  · simp only [div_eq_mul_inv]
    exact tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hs)
  have hi : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine Tendsto.prodMk_nhds ?_ hi
  have hh := (tendsto_const_nhds (x:=s)).sub hi
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have h : 0 < u := hu
    linarith only [(div_lt_iff₀ h).mp (Nat.lt_floor_add_one (s/u))]
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h : 0 < u := hu
  exact (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg hs.le h.le))

theorem tuned {L : ℝ}
    (hs : s ∈ Ioo (0:ℝ) V₀)
    (h : ∀ᶠ q : ℝ × ℝ in 𝓝 (s,0), Charged μ ν X (Z.score q.1 q.2) M L n) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (⌊s/u⌋₊:ℝ)*u ≤ V₀ ∧
      Charged μ ν X (Z.score (⌊s/u⌋₊*u) u) M L n := by
  have he : ∀ᶠ q : ℝ × ℝ in 𝓝 (s,0), q.1 ≤ V₀ :=
    ((continuous_fst.tendsto (s,(0:ℝ))).eventually
      (eventually_lt_nhds hs.2)).mono fun _ hv ↦ le_of_lt hv
  exact (rounding hs.1).2.eventually (he.and h)

end Bridge

end Mosaic

end PMix.Fixed
