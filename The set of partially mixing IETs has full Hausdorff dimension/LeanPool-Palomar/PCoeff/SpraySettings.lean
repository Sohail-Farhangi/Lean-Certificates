module

public import PCoeff.SprayReduce

/-! # Sampling constants measured in units of a full traversal -/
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


namespace Spray
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake Prism.Shape Traverse.Region Return
variable {J D n₁ : ℕ} {M₀ : List (Arrow (Fin k))}


def radius (J : ℕ) (w h g : ℝ) := (J:ℝ) * (w*h/(16*|g|))/4

theorem settings (hJ : 12 ≤ J) (hk : k*J < N)
    (hd : 0 < d) (hg : 0 < |g|) (hh : 0 < h)
    (hl : |g| ≤ N*d) (hw : 16*need N*d ≤ b) :
    ∃ (n : ℕ) (τ : ℝ), 0 < n ∧ |n*g| ≤ (N+1)*d ∧ 2*|n*g| < b ∧
      Fit k J (N*N) n b g h d (radius J b h g) τ := by
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have he : (N:ℝ)+1 ≤ need N := by
    unfold need
    linarith only [hN,mul_self_nonneg (N:ℝ)]
  have h₀ : 0 < need N := lt_of_lt_of_le (by positivity) he
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hw
  let a := b*h/(16*|g|)
  have ha : 0 < a := by unfold a; positivity
  have ht : a/h*|g| = b/16 := by unfold a; field_simp
  have hs : 12 ≤ (J:ℝ) := by exact_mod_cast hJ
  have hc : 3*a ≤ radius J b h g := by
    change _ ≤ (J:ℝ)*a/4
    linarith only [mul_le_mul_of_nonneg_right hs ha.le]
  have hc' : 3*radius J b h g < J*a := by
    change 3*((J:ℝ)*a/4) < _
    linarith only [mul_pos (show 0 < (J:ℝ) by linarith only [hs]) ha]
  obtain ⟨n,hn,ha',hf⟩ := fit (h:=h) (b:=b) hk hd hg hl ha hc hc'
    (by rw [ht]; linarith only [hb]) (by rw [ht]; linarith only [hw])
  exact ⟨n,a,hn,ha',by linarith only [ha',hw,mul_le_mul_of_nonneg_right he hd.le,hb],hf⟩

end Spray
end Riding
end Defect
end PMix.Fixed
