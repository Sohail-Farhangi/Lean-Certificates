module

public import PCoeff.CavitySector
public import PCoeff.CavitySeries

/-! # Volume of all two-sided tags of a given order -/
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

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}


def legal (p : Rows (Fin k)) (i : Fin k) (f g : Fin k → ℕ) (n : ℕ) :=
  f i = 0 ∧ g i = 0 ∧ (∀ m, 0 < f m → g m = 0) ∧
    (∀ m, 0 < g m → position p.top (Pi.single m 1) i = 1) ∧
    (n = 0 ∨ ∃ m, k*n < max (f m) (g m))

theorem bounded (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (h : legal p i f g N₀) :
    volume (sector p i f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  obtain ⟨hf,hg,hc,ht,rfl|⟨m,hm⟩⟩ := h
  · exact crude p i f g
  rcases lt_max_iff.mp hm with hh|hh
  · exact gain hp ho hf hc hh
  have h₀ : 0 < g m := Nat.zero_le _ |>.trans_lt hh
  have h₁ : f m = 0 := Nat.eq_zero_of_not_pos fun he ↦ h₀.ne' (hc _ he)
  have hi : 1 ≤ k := Nat.zero_lt_of_lt i.isLt
  have hn : N₀ ≤ k*N₀ := Nat.le_mul_of_pos_left _ hi
  have hs : N₀ + f m + g i ≤ f i + g m := by omega
  exact save hs (ht m h₀) _ (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2.1)

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
