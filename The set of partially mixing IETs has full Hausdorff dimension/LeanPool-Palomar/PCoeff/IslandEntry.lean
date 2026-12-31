module

public import PCoeff.IslandHit

/-! # The two estimates needed at a prescribed interval -/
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


def AtEntry (Q P : ℕ → ℕ) (K : ℕ) (H : ℕ → Row k) (B ζ a η : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ b n i, Slice Q P K b n i m →
    ((P i - b:ℕ):ℝ) ≤ ζ*m → ((b - P i:ℕ):ℝ) ≤ ζ*m →
    ∀ t ∈ band B (H b), a*m < ((hits H η t b n).card:ℝ)

def InRun (Q P : ℕ → ℕ) (H : ℕ → Row k) (B ζ a η : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ i j, j + m ≤ 2*Q i → ζ*m < (j:ℝ) →
    ∀ t ∈ band B (H (P i + j)), a*m < ((hits H η t (P i+j) m).card:ℝ)

variable {ζ : ℝ}
theorem beforeRun (T : Layout Q P K) (hs : SparseHits D h (plan Y Q P) ω) (hz : 0 < ζ) :
    ∀ᶠ m : ℕ in atTop, ∀ b n i, Slice Q P K b n i m → ζ*m < ((P i-b:ℕ):ℝ) →
    ∀ t ∈ band D.B (height A h ω b),
      (D.a*ζ)*m < ((hits (height A h ω) D.η t b n).card:ℝ) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hs
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hz).eventually
    (eventually_ge_atTop (L:ℝ))] with m hm b n i h hi t ht
  have hl : L ≤ P i-b := by exact_mod_cast hm.trans hi.le
  have hx := h.fits
  have hg := h.gap_lt
  have hp : b ≤ P i := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le,Nat.cast_zero] at hi
    exact hi.not_ge (by positivity)
  have hc := (hL _ hl b (no_forced Y T (i:=i) (by omega) (by omega) D.frac)).1 t ht
  rw [mul_assoc]
  exact ((mul_lt_mul_of_pos_left hi D.frac).trans hc).trans_le
    (Nat.cast_le.mpr (inc_hits _ _ _ le_rfl (by omega)))

end Islands

end PMix.Fixed
