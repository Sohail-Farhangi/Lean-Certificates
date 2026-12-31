module

public import PCoeff.HarborPeriod

/-! # A first return gives a small linear form -/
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


theorem Fast.word (h : Fast p x d n i j) (hp : p.Valid) (hx : ∀ i, 0 < x i) :
    ∃ U : List (Fin k), U.length+1 < n ∧ |x ⬝ᵥ period p i j U| < d := by
  obtain ⟨a,ha,m,hm,hn,hb,_⟩ := h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨U,hf,hU,_⟩ := orbit_word hp hx (hp.iet_mem hx ha.1) m
  refine ⟨U,by omega,?_⟩
  rw [Function.iterate_succ_apply] at hb
  have hh := endpoint hp hx hf
  have ht := hp.iet_apply hx ha.1
  rw [period_eq hp]
  have h₀ : position p.top x i ≤ a := ha.1.1
  have h₁ : a < position p.top x i + d := ha.2
  have h₂ : position p.top x j ≤ (p.iet x)^[m] (p.iet x a) := hb.1.1
  have h₃ : (p.iet x)^[m] (p.iet x a) < position p.top x j + d := hb.2
  rw [abs_lt]
  constructor <;> linarith only [hh,ht,h₀,h₁,h₂,h₃]

end Harbor
end RankBand
end PMix.Fixed
