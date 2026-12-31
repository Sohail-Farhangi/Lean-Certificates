module

public import PCoeff.MosaicBounds
public import PCoeff.MosaicMass
public import PCoeff.MosaicWinner

/-! # A complete bottom tour with an exposed winner -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


structure Sweep (p : Rows (Fin k)) (w i : Fin k) (L : List (Fin k))
    (l : List (Arrow (Fin k))) : Prop where
  rail : Rail p w
  before : ∃ U, p.top = U ++ i::(L++[w])
  last : ∃ B, p.bottom = B++[i]
  walk : Walk p l p
  shear : ∀ x : Fin k → ℝ, product ℝ l *ᵥ x = x + spanLen (L++[w]) x • atom i

namespace Sweep
variable (h : Sweep p w i L l)
include h

theorem tail (x : Fin k → ℝ) :
    tip p.top x i + spanLen (L++[w]) x = ∑ j, x j := by
  obtain ⟨U,ht⟩ := h.before
  have hn := h.rail.ok.1
  rw [ht] at hn
  have hi : i ∉ U := fun hi ↦ hn.disjoint hi List.mem_cons_self
  rw [← spanLen_full h.rail.ok.1 (fun j ↦ (h.rail.ok.2.2 j).1) x,tip,ht,
    position_at _ _ hi,spanLen_append]
  simp [spanLen,add_assoc]

theorem rear (x : Fin k → ℝ) : tip p.bottom x i = ∑ j, x j := by
  obtain ⟨B,hb⟩ := h.last
  have hn := h.rail.ok.2.1
  rw [hb] at hn
  have hi : i ∉ B := fun hi ↦ hn.disjoint hi (by simp)
  rw [← spanLen_full h.rail.ok.2.1 (fun j ↦ (h.rail.ok.2.2 j).2) x,tip,hb,
    position_at _ _ hi,spanLen_append]
  simp [spanLen]

theorem suffix : (i::(L++[w])).Nodup := by
  obtain ⟨U,ht⟩ := h.before
  have hn := h.rail.ok.1
  rw [ht] at hn
  exact (List.nodup_append'.mp hn).2.1

theorem shift (x : Fin k → ℝ) : p.jump x i = spanLen (L++[w]) x := by
  have he := h.tail x
  have hf := h.rear x
  unfold tip at he hf
  unfold Rows.jump
  linarith

end Sweep

end Mosaic

end PMix.Fixed
