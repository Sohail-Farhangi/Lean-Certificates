module

public import PCoeff.BulkChart
public import PCoeff.BulkSelect

/-! # Feeding the two stationary volume regimes into the loss bounds -/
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

open Peak Return
variable {π : Equiv.Perm (Fin k)} (S : Shining π)


def chartSection := sectionOf S.cut S.margin _ S.bd

theorem usable (hk : 4 ≤ k) (h : Regular S) (hi : (chartSection S).Insert Set.univ true) :
    ∃ c, Budget (chartSection S) c := by
  obtain ⟨κ,hκ⟩ := principal S h
  obtain ⟨hc,h₁,h₂⟩ := fixed_leading S.cut S.margin S.standard S.clean _ S.bd hk
    (principal_of_geo S.cut S.margin S.standard S.clean _ hκ)
  have hh := (chartSection S).lower_loss Set.univ hk hc hi h₂
  simp only [all_orders] at hh
  exact ⟨_,hc,h₁,hh⟩

theorem omitted (hk : 4 ≤ k) (h : Abundant S) {c : ℝ}
    (hc : 0 < c) (hi : AtMost k (D k true) c) :
    Budget (chartSection S) c :=
  ⟨hc,fun t ht _ ↦ fixed_secondary S.cut S.margin S.standard S.clean _ S.bd hk
    (secondary S h) t ht,hi⟩

end Prism
end PMix.Fixed
