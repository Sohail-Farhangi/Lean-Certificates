module

public import PCoeff.AtlasSetup
public import PCoeff.AtlasRestriction
public import PCoeff.AbsoluteBand

/-! # A reduced annulus criterion for the original frequency test -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

namespace Atlas
variable (U : Atlas n)

open PMix.Fixed
variable (B : Fixed.Absolute.Frame U.ch.row)


theorem fit_up (hk : 4 ≤ n+2) (hb : 4 ≤ B.dim) :
    ∃ K : ℝ, ∀ {D : Settings (B.bundle U.label)} {δ : ℝ} {ω : ℕ → Fin U.m},
      K ≤ D.B → Fit D δ (U.shrunk B) ω → ∃ T ε, Fit (A:=U.mat) T ε U.initialHeight ω := by
  have : NeZero B.dim := ⟨by omega⟩
  have he (i a b) : 1 ≤ U.mat i a b := one_le_product (U.mat_positive i a b)
  have hu (i) : IsUnit (U.mat i) := (U.ch.cut.loop (U.label i).word).product_isUnit ℝ
  obtain ⟨ε,hg,hd⟩ := setup hk he hu U.initial_ge
  obtain ⟨C,hC,hM⟩ := stretch_exists hg.adm
  refine ⟨C/ε,?_⟩
  intro D δ ω hK h
  refine ⟨⟨C,D.a,D.η,D.c,hC,D.frac,D.half,D.rad,D.rate,hM⟩,ε,hg,
    fun i ↦ (U.ch.cut.loop (U.label i).word).lattice,hd,?_,?_⟩
  · filter_upwards [h.bands] with m hm b t ht
    have hh := hd.image (Admissible.words hg.adm (word ω b))
    have hl : t ∈ band D.B (height (B.bundle U.label) (U.shrunk B) ω b) := by
      rw [U.restricted B]
      exact B.inc_band hh hg.pos (by linarith only [hC]) hK ht
    exact (hm b t hl).trans_le (Nat.cast_le.mpr (B.inc_hits (U.restricted B ω) _ _ _ _))
  intro r hr
  filter_upwards [h.initial_compact hr] with m hm t ht
  exact (hm t ht).trans_le (Nat.cast_le.mpr (B.inc_hits (U.restricted B ω) _ _ _ _))

end Atlas

end PMix.Lineage
