module

public import PCoeff.SmallCentres

/-! # The thin boundary criterion from linear forms on endpoint coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}


include C M hs hc in
theorem catalogue_thin (H : Catalogue W)
    (h : ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n) :
    (gauge C M).Thin W := by
  obtain ⟨D,d,ρ,hD,hd,hρ,hc'⟩ := small_centres C M hs hc W H
  let G := gauge C M
  have he := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr G.ab) hd)
  have hm : 0 ≤ G.letterSize := G.mass_nn _ _
  refine ⟨h,G.K^2*(D+G.letterSize),max ρ (exp ((G.a-G.b)*d)),
    mul_nonneg (sq_nonneg _) (add_nonneg hD.le hm),
    ⟨lt_max_of_lt_left hρ.1,max_lt hρ.2 he⟩,?_⟩
  filter_upwards [hc'] with u hu j
  exact G.centred (pressureCeiling C M) hD.le hρ.1 _ (hu j)

include C M hs hc in
theorem catalogue_upper (H : Catalogue W)
    (h : ∀ n w, ∀ᶠ u in 𝓝[>] (0:ℝ), w ∈ (W u).safe n)
    {R : Orders k} (hR : presents R r) (hg : Guarded W) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), ∃ H : Margin r A J (k-σ), ∃ B : Boundary C H W,
      (sectionOf C H W B).Cover R :=
  covered C M W (catalogue_thin C M hs hc W H h) hs hR hg

end Return

end PMix.Fixed
