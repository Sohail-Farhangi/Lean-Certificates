module

public import PCoeff.RainStart
public import PCoeff.RainPair
public import PCoeff.RainId
public import PCoeff.RankAlign
public import PCoeff.RankSorted
public import PCoeff.RankDeficit

/-! # The starting rank and visit vector determine the complete word -/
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

namespace Rain
variable {F G : Set ℝ}

open Prism.Hinge.Rank
variable {P Q : Fin (n+1) → ℝ} {σ : Equiv.Perm (Fin (n+1))}


theorem word (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hU : follows p x U a (a-d)) (hV : follows p x V b (b-d))
    (lU : U.length = n+1) (lV : V.length = n+1) (hv : vector U = vector V)
    (hi : Function.Injective (fun i : ℕ ↦ (p.iet x)^[i] a))
    (hj : Function.Injective (fun i : ℕ ↦ (p.iet x)^[i] b))
    (he : rank (p.iet x) (n+1) a a = rank (p.iet x) (n+1) b b) : U = V := by
  obtain ⟨σ,hσ⟩ := sorted (sample (p.iet x) (n+1) a) (sample (p.iet x) (n+1) b)
  have hs := start hσ hi hj he
  have hS : Same (names U lU) (names V lV) := same (by rw [list_names,list_names,hv])
  have hN : names U lU = names V lV ∘ σ :=
    alignPieces hp hx (sample_inj hi _) (deck_names hU lU)
      (fun i ↦ deck_names hV lV (σ i)) hσ (hS.permute σ)
  have ha : Function.Injective (p.iet x ∘ sample (p.iet x) (n+1) a) := by
    rw [← sample_next]; exact sample_inj (next_inj hi) _
  have hb : Function.Injective (p.iet x ∘ sample (p.iet x) (n+1) b) := by
    rw [← sample_next]; exact sample_inj (next_inj hj) _
  have hc := pairing hp hx hs (deck_march hU lU) (deck_march hV lV) ha hb hσ
    (deck_names hU lU) (by rw [hN]; exact fun i ↦ deck_names hV lV (σ i))
  have hh : names U lU = names V lV := by
    rw [hN]; funext i; rw [Function.comp_apply,cycle_id hs hc]
  exact (list_names lU).symm.trans ((congrArg List.ofFn hh).trans (list_names lV))

end Rain
end Harbor
end RankBand
end PMix.Fixed
