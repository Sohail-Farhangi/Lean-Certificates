module

public import PCoeff.DuskAway
public import PCoeff.MeshLimits
public import PCoeff.MeshAvoid

/-! # A nonzero leading coefficient separates three width scales -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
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

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

open Radial
variable {α : Type*} {F₀ : Filter α} {a₀ u₀ b₀ : α → ℝ}

theorem dominates (h : Corner F₀ a₀ u₀)
    (hb : Tendsto (fun t ↦ b₀ t / u₀ t) F₀ (𝓝 0))
    (hd : s ≠ 0 ∨ a ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ t in F₀, b₀ t < |s + a₀ t * a + u₀ t * c| := by
  by_cases hs : s ≠ 0
  · have hh : Tendsto b₀ F₀ (𝓝 0) := by
      simpa only [div_mul_cancel₀ _ (h.small _).ne',zero_mul] using hb.mul h.tiny
    have hr := (((h.lim.mul_const a).const_add s).add (h.tiny.mul_const c)).abs
    rw [zero_mul,add_zero,zero_mul,add_zero] at hr
    exact hh.eventually_lt hr (abs_pos.mpr hs)
  push Not at hs
  replace hd := hd.resolve_left (not_not.mpr hs)
  subst s
  by_cases ha : a = 0
  · subst a
    have hc := hd.resolve_left (not_not.mpr rfl)
    filter_upwards [hb.eventually (gt_mem_nhds (abs_pos.mpr hc))] with t ht
    rwa [mul_zero,add_zero,zero_add,abs_mul,abs_of_pos (h.small t),mul_comm,← div_lt_iff₀ (h.small t)]
  have hh : Tendsto (fun t ↦ b₀ t / a₀ t) F₀ (𝓝 0) := by
    simpa only [← mul_div_assoc,div_mul_cancel₀ _ (h.small _).ne',zero_mul] using hb.mul h.rel
  have hr := ((h.rel.mul_const c).const_add a).abs
  rw [zero_mul,add_zero] at hr
  filter_upwards [hh.eventually_lt hr (abs_pos.mpr ha)] with t ht
  have hg : a₀ t * a + u₀ t * c = (a + (u₀ t / a₀ t)*c) * a₀ t := by
    have := h.pos t
    field_simp
  rwa [zero_add,hg,abs_mul,abs_of_pos (h.pos t),← div_lt_iff₀ (h.pos t)]

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
