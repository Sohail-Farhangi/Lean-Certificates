module

public import PCoeff.Orders
public import PCoeff.Location

/-! # A section and its dimension target -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

open Pressure

/-- The same section is used for all coefficients. -/
structure Section (k : ℕ) where
  alphabet : Type
  states : Type
  gauge : Gauge alphabet
  tests : ℝ → Window alphabet states
  top : gauge.b = k
  data : Data gauge tests

namespace Section
variable (S : Section k) (R : Orders k)

def p (u : ℝ) := root S.gauge S.tests u
def rhs (p : ℝ) := ambient k - ((k:ℝ) - p) / 2

theorem limit : Tendsto S.p (𝓝[>] 0) (𝓝 (k:ℝ)) :=
  S.top ▸ S.data.approaches

/-- Upper-cover obligation: a finite removable family lets us use
the covering estimate for the surviving words. -/
def Cover : Prop :=
  ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ p ∈ Icc S.gauge.a S.gauge.b,
    Removes S.gauge (S.tests u) p →
    (inClass R false (pm u)).toReal ≤ rhs (k:=k) p

/-- Lower-bound obligation, allowing a uniform threshold on the tilt.
The specified histories must realize both inequalities at exactly u. -/
def Insert (g : Bool) : Prop :=
  ∃ l : ℝ, l < S.gauge.b ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ p ∈ Ico S.gauge.a S.gauge.b,
      l < p → Enough S.gauge (S.tests u) p →
      rhs (k:=k) p ≤ (inClass R g (both u)).toReal

end Section
end PMix.Fixed
