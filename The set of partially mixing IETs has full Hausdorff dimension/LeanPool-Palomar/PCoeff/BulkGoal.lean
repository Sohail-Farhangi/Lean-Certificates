module

public import PCoeff.BulkPure
public import PCoeff.TrapReach
public import PCoeff.ShiningFamily

/-! # Reduction of Theorem C to stationary return volumes -/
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


open Peak PMix.Lineage
variable {n : ℕ} {π : Equiv.Perm (Fin (n+2))} (S : Shining π)

def First {k : ℕ} {π : Equiv.Perm (Fin k)} (S : Shining π) := Solitary S.row ∧ Regular S

theorem first (hk : 4 ≤ n+2) (h : First S) : ∃ c, Budget (chartSection S) c :=
  usable S hk h.2 (genuine S hk h.1 (Mosaic.reach_shining S))

structure Test (k : ℕ) : Prop where
  witness : ∃ S : Shining (Fin.revPerm (n := k)), First S
  alternative : ∀ (π : Equiv.Perm (Fin k)) (S : Shining π), First S ∨ Abundant S

theorem pass (hk : 4 ≤ n+2) (h : Test (n+2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, Expansion (n+2) (P (n+2) g) c ∧
      Expansion (n+2) (D (n+2) g) c := by
  obtain ⟨T,hT⟩ := h.witness
  obtain ⟨c,hc,_,hD⟩ := first T hk hT
  apply select hk (lighted hk) (clans hk) (in_clans hk) (light_covers hk)
  intro i
  rcases h.alternative _ (bright hk i) with hi|hi
  · exact first _ hk hi
  exact ⟨c,omitted _ hk hi hc hD⟩

theorem theoremC_of_stationary (h : ∀ k, 4 ≤ k → Test k) : TheoremC := by
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  exact pass hk (h _ hk)

end Prism
end PMix.Fixed
