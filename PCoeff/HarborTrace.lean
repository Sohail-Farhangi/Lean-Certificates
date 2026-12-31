module

public import PCoeff.HarborVertical
public import PCoeff.HarborWord
public import PCoeff.HarborCoefficient

/-! # Matching by nonzero lattice periods in a rectangle -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
variable {A G B : Set ℝ}

open PMix.Window PMix.Fixed.Absolute.Frame
variable {w o : Fin k} {L R : List (Fin k)}


def Fits (x z : Fin k → ℝ) (d : ℝ) (m : ℕ) (v : Fin k → ℝ) :=
  Grid v ∧ v ≠ 0 ∧ 0 < |x ⬝ᵥ v| ∧ |x ⬝ᵥ v| < d ∧ -(m:ℝ) ≤ z ⬝ᵥ v ∧ z ⬝ᵥ v ≤ 0

def Traced (p : Rows (Fin k)) (x z : Fin k → ℝ) (d : ℝ) (m : ℕ) :=
  ∃ (w : Fin k) (v : Fin k → Option (Fin k)), Function.Injective v ∧
    ∀ i j, i ≠ w → v i = some j → ∃ U : List (Fin k),
      U.length+1 < m ∧ Fits x z d m (period p i j U) ∧ 1 ≤ period p i j U w

theorem traced (hp : Standard p) (hx : ∀ i, 0 < x i) (hi : Independent x)
    (hz : z ∈ cone p) (ht : Suspend.total p z = 1) (h : Paired p x d n) :
    Traced p x z d n := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨hp,o,w,L,R,_,hl,hr⟩ := hp
  refine ⟨w,v,hv,fun i j h₀ h₁ ↦ ?_⟩
  obtain ⟨U,hU,hx'⟩ := (he i j h₁).word hp hx
  have hc := coefficient (L:=o::L) hp hl hr h₀ j U
  have hn : period p i j U ≠ 0 := by
    intro hn
    rw [hn,Pi.zero_apply] at hc
    norm_num at hc
  have hg := period_grid p i j U
  obtain ⟨h₂,h₃⟩ := vertical hp hz ht i j U
  refine ⟨U,hU,⟨hg,hn,abs_pos.mpr (hi _ hg hn),hx',?_,h₃⟩,hc⟩
  have hm : (U.length:ℝ) + 2 ≤ n := by exact_mod_cast (show U.length+2 ≤ n by omega)
  linarith

end Harbor
end RankBand
end PMix.Fixed
