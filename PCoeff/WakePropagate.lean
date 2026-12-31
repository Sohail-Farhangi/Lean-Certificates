module

public import PCoeff.WakeSweep
public import PCoeff.WakeSample

/-! # A short horizontal comparison propagated from an arbitrary visit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]


structure Fit (k J F n : ℕ) (w g h d t τ : ℝ) : Prop where
  positive : 0 < τ
  period : 3*τ ≤ t
  count : 3*t < J*τ
  width : 10*(τ/h*|g|) < w
  test : ∃ N m : ℕ, ∃ s : ℝ, |s| = d ∧ k*J < N ∧ N*m ≤ F ∧
    N*|m*s-n*g| < |g| ∧ radius N (m*s) (n*g) |g| h τ + |g| ≤ 2*(τ/h*|g|)

variable {J D n₁ : ℕ}

theorem propagate (Z : Floor W p x z d P)
    (hc : Fit k J D n₁ (x i) (p.jump x i) (height p z i) c t τ)
    (ha : ¬ Avoid W P p x z i t q) (hn : q ∉ sweep W c t τ (n₁*p.jump x i) J D) :
    W.V.move (2*t) q ∉ miss W (n₁*p.jump x i) (n₁*height p z i) := by
  obtain ⟨N,m,s,hs,hk,hD,hb,he⟩ := hc.test
  have hτ := hc.positive
  have hh := Z.high i
  have hh' : 0 ≤ buffer |p.jump x i| (height p z i) τ := by unfold buffer; positivity
  obtain ⟨j,u,y,hu,hy,he'⟩ := sample Z hτ hc.period hc.count
    (by unfold radius buffer; positivity) he hc.width ha
  obtain ⟨hu',hv,hu''⟩ := margins hh' hu
  rw [sweep,mem_iUnion,not_exists] at hn
  have hn' := hn j
  rw [mem_preimage,he',mem_union,mem_preimage,not_or,← hs] at hn'
  have ht := grid_lt hτ j
  have hp := transport Z hτ hu' hv hy ht.1 ht.2 hk hu'' (j:=n₁) rfl hb (m:=m)
    (s:=s) rfl hD hn'.1 hn'.2
  rwa [← he',← W.V.add,sub_add_cancel] at hp

end Wake
end Riding
end Defect
end PMix.Fixed
