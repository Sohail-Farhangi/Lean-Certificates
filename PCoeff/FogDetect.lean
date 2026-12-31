module

public import PCoeff.FogAdjacent
public import PCoeff.FogSwap

/-! # Detection by one full row and the other row with a single omission -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}


theorem terminal_of (hi : i ∈ A) : ∃ j, Terminal A j := by
  induction A using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton U j _ => exact ⟨j,U,rfl⟩

theorem detect (hk : 3 ≤ k) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hz : ∀ m, 0 < height p z m) (i j : Fin k) :
    (∀ x, Only p.top p.bottom j x → x = 0) ∨
    (∀ x, Only p.bottom p.top i x → x = 0) := by
  obtain ⟨a,ha⟩ := terminal_of (hp.2.2 i).1
  obtain ⟨b,hb⟩ := terminal_of (hp.2.2 i).2
  have he := different hp hz ha hb
  by_contra! hn
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := hn
  have ht := fun m ↦ (hp.2.2 m).1
  have hv := fun m ↦ (hp.2.2 m).2
  exact no_swap hk hp ho ha hb
    (hy.adjacent hb hp.2.1 hv ha hp.1 ht he.symm hy')
    (hx.adjacent ha hp.1 ht hb hp.2.1 hv he hx')

end Strand

end Hinge

end Prism
end PMix.Fixed
