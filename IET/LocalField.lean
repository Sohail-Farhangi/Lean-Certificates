module

public import IET.LocalCovariance
public import IET.ExtractionModulo

/-! # The actual field substitution and expanding scalar -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Boundary IET.Prefix IET.Hierarchy Filter MeasureTheory Set Mixing ProbabilityTheory
open IET.QuotientLine
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)

local notation "Ω" => X T ι σ m c N
local notation "Y" => Phase (Lattice a)
local notation "H" => Phase (Lattice t)

local instance (k : ℕ) : Countable (Multiplicative (Lattice k)) :=
  Multiplicative.ofAdd.surjective.countable


def fieldStep (x : Ω) : Scalars k ≃+* Scalars k :=
  (Slide.Change.scalars (M.polys x)).symm

def growth (k : ℕ) (x : Ω) : Scalars k :=
  algebraMap (Polys k) (Scalars k) (Pairing.multiplier (k := k) x)

theorem pulls (x : Ω) :
    Extraction.Pulls (algebraMap (Polys k) (Scalars k)) (M.transfer x).full (M.fieldStep x).symm := by
  intro p
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (M.polys x) p).symm

end IET.Chart.Dynamics.Mark
end
