module

public import PCoeff.GateRay

/-! # Dominance among the three scales along a logarithmic ray -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Ray
variable (r : Ray K η)
include r


theorem dominates {b : ℝ → ℝ} (hb : Tendsto (fun u ↦ b u/u) (𝓝[>] 0) (𝓝 0))
    (hd : s ≠ 0 ∨ a ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), b u < |s + Axis.width η u * a + u * c| := by
  have hu : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  by_cases hs : s ≠ 0
  · have hh : Tendsto b (𝓝[>] 0) (𝓝 0) := by
      have hv := hb.mul hu
      rw [zero_mul] at hv
      exact hv.congr' (unit_small.mono fun _ h ↦ div_mul_cancel₀ _ h.1.ne')
    have hr := (((r.small.mul_const a).const_add s).add (hu.mul_const c)).abs
    rw [zero_mul,add_zero,zero_mul,add_zero] at hr
    exact hh.eventually_lt hr (abs_pos.mpr hs)
  push Not at hs
  replace hd := hd.resolve_left (not_not.mpr hs)
  subst s
  by_cases ha : a = 0
  · subst a
    have hc := hd.resolve_left (not_not.mpr rfl)
    filter_upwards [unit_small,hb.eventually (gt_mem_nhds (abs_pos.mpr hc))] with u hu ht
    rwa [mul_zero,add_zero,zero_add,abs_mul,abs_of_pos hu.1,mul_comm,← div_lt_iff₀ hu.1]
  have hh : Tendsto (fun u ↦ b u / Axis.width η u) (𝓝[>] 0) (𝓝 0) := by
    have hv := hb.mul r.rel
    rw [zero_mul] at hv
    refine hv.congr' ?_
    filter_upwards [unit_small] with u hu
    rw [← mul_div_assoc,div_mul_cancel₀ _ hu.1.ne']
  have hr := ((r.rel.mul_const c).const_add a).abs
  rw [zero_mul,add_zero] at hr
  filter_upwards [unit_small,hh.eventually_lt hr (abs_pos.mpr ha)] with u hu ht
  have hp := Axis.width_pos η hu.1
  have hg : Axis.width η u * a + u * c = (a + (u / Axis.width η u)*c) * Axis.width η u := by
    field_simp
  rwa [zero_add,hg,abs_mul,abs_of_pos hp,← div_lt_iff₀ hp]

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
