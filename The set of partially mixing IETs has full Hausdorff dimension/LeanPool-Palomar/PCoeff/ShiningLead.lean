module

public import PCoeff.TheoremB
public import PCoeff.PrincipalLead
public import PCoeff.Secondary

/-! # Channel tests for the leading pressure correction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open Peak Pressure PMix.Lineage
open scoped Classical
variable {n k : ℕ}

namespace Asymptotic
open Return PMix.Fixed.Clock
variable {π : Equiv.Perm (Fin (n+2))} (S : Shining π)


def Hits (κ : ℝ) := GeoLead (test S.row S.L S.R) κ

def Excess := Secondary S.cut S.margin (test S.row S.L S.R)

def coefficient (κ : ℝ) := κ / (2*(sectionLit S).gauge.rateCut)

theorem lead_signs (hk : 4 ≤ n+2) {κ : ℝ} (h : Hits S κ) :
    0 < coefficient S κ ∧
    (∀ t, 0 < t → t < coefficient S κ → (sectionLit S).belowOne t) ∧
    (∀ t, coefficient S κ < t → (sectionLit S).aboveOne t) :=
  fixed_leading S.cut S.margin S.standard S.clean _ S.bd hk
    (principal_of_geo S.cut S.margin S.standard S.clean _ h)

theorem excess_signs (hk : 4 ≤ n+2) (h : Excess S) :
    ∀ t, 0 < t → (sectionLit S).belowOne t :=
  fixed_secondary S.cut S.margin S.standard S.clean _ S.bd hk h

end Asymptotic
end PMix.Fixed
