module

public import PCoeff.IslandInterior
public import PCoeff.IslandAgree
public import PCoeff.GateFoothold

/-! # Products on the free stretch ending at a prescribed entry -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}

open PMix.Window.Gate
variable {ι : Type} {g : ι → β} {w : ℕ → ι} {L l : ℕ} {σ c ζ : ℝ}


theorem leading_free (T : Layout Q P K) (hd : m ≤ 2*Q i) :
    multiply A (segment (insertAt Y Q P (g ∘ w)) (P i-m) m) =
      multiply (A ∘ g) (segment w (P i-m) m) := by
  have hh := hd.trans (gap_ge Q K i)
  have hb := T.first i
  have he : segment (insertAt Y Q P (g ∘ w)) (P i-m) m = (segment w (P i-m) m).map g := by
    apply agree g (w:=fun j ↦ w (P i-m+j))
    intro j hj
    exact free_site Y _ (before T (i:=i) (j:=P i-m+j) (by omega) (by omega))
  rw [he,multiply,List.map_map]
  rfl

def future (Y : ℤ → β) (A : β → Square k) (Q : ℕ → ℕ) (i j : ℕ) :=
  A (Y (-(Q i:ℤ)+j))

end Islands

end PMix.Fixed
