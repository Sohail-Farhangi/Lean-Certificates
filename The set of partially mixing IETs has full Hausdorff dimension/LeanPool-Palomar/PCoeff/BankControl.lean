module

public import PCoeff.BankNormal
public import PCoeff.BankPay
public import PCoeff.MosaicPrefix
public import PCoeff.PrismChart

/-! # The hypotheses that follow a comparison along its path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


structure Control (D T : ℝ) (p : Rows (Fin k)) (x z f : Fin k → ℝ) (s : ℝ) : Prop where
  valid : p.Valid
  live : ∀ i, 0 < x i
  positive : ∀ i, 0 < height p z i
  short : height p z ⬝ᵥ f ≤ T
  loss : volumeLoss p x f s + |s| ≤ D

theorem Control.safe (h : Control D T p x z f s) :
    Safe D T x (height p z) := by
  refine ⟨h.positive,?_⟩
  intro i hi
  have hh := h.loss.trans_lt hi
  have he : share (good p x f s)ᶜ (base x) + |s| + 2*0 < x i := by simpa [volumeLoss] using hh
  obtain ⟨t,hg,h₁,h₂⟩ := witness h.valid h.live le_rfl he
  have ha : first s t ∈ piece p.top x i := by
    rw [add_zero] at h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨U,hu,hm,hf⟩ := hg.2.2
  have ht := h.short
  rw [← roof_eq h.valid hf] at ht
  cases U with
  | nil => contradiction
  | cons j U =>
    rw [follows] at hm
    obtain rfl := piece_unique h.live ha hm.1 (h.valid.2.2 i).1 (h.valid.2.2 j).1
    change cost (height p z) (i::U) ≤ T at ht
    rw [show i::U = [i]++U from rfl,cost_add,cost_one] at ht
    exact (le_add_of_nonneg_right (cost_nn h.positive _)).trans ht

theorem loss_drop (hl : Walk p l r) (hp : p.Valid) (hx : Widths l x y) (f : Fin k → ℝ)
    (s : ℝ) :
    volumeLoss r y (undo l f) s ≤ volumeLoss p x f s := by
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right (finite_base x))
  intro t ht
  refine ⟨?_,hl.base_subset hp hx ht.2⟩
  intro hg
  apply ht.1
  apply (common hl hp hx ht.2).mp
  rwa [cancel hl]

end Bank

end Traverse
end PMix.Fixed
