module

public import PCoeff.Survivor
public import PCoeff.Reenter

/-! # Excising exceptional paths and first returns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

open Radial Radial.Upper Pressure
namespace Section
variable (S : Section k) (R : Orders k)

def Excision (T : Atlas S.gauge k) : Prop :=
  ∃ Bad : Set (Space k), dimH Bad ≤ ENNReal.ofReal (rhs (k:=k) S.gauge.a) ∧
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → ∀ F : Finset (Word S.alphabet n),
      (↑F : Set (Word S.alphabet n)) ⊆ ((S.tests u).allow n)ᶜ → ∀ π ∈ R,
        lengths π false (pm u) ⊆ Bad ∪ reenter (T.survivor (↑F : Set (Word S.alphabet n))ᶜ)

theorem rhs_nn (hk : 2 ≤ k) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ rhs (k:=k) p := by
  have he : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold rhs ambient
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  linarith

theorem from_excision (hk : 2 ≤ k) (T : Atlas S.gauge k)
    (h : S.Excision R T) : S.Cover R := by
  obtain ⟨Bad,hB,h⟩ := h
  filter_upwards [h] with u hu p hp hf
  obtain ⟨n,hn,F,hF,hq⟩ := hf
  have h₀ := rhs_nn hk (S.gauge.apos.trans hp.1)
  have hm : rhs (k:=k) S.gauge.a ≤ rhs (k:=k) p := by
    unfold rhs
    linarith [hp.1]
  have ht := T.survivor_dim (by omega) hp h₀ hn _ hq.le
  have h₁ : inClass R false (pm u) ≤ ENNReal.ofReal (rhs (k:=k) p) := by
    refine iSup₂_le fun π hπ ↦ (dimH_mono (hu n hn F hF π hπ)).trans ?_
    rw [dimH_union]
    exact sup_le (hB.trans (ENNReal.ofReal_le_ofReal hm)) ((reenter_dim _).trans ht)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq (ENNReal.toReal_ofReal h₀)

end Section

end PMix.Fixed
