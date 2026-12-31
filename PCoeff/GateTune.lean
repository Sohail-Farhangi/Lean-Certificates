module

public import PCoeff.GateAbsorb
public import PCoeff.GateTolerance

/-! # Selecting simultaneous growth, phase and probability parameters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable [Fintype ι] {P : Dictionary ι} {L : ℕ} {γ : ℝ}


structure Tune (k : ℕ) (B δ σ c η ζ : ℝ) (L : ℕ) : Prop where
  cost : 0 < c
  rad : 0 < η
  eta : η+B*η < 1
  frac : 0 < ζ
  half : ζ ≤ c/2
  tol : ∀ j m : ℕ, (j:ℝ) ≤ ζ*m → B^j ≤ exp (c*m) ∧ B^j ≤ exp (σ/4*m)
  gap : ∀ᶠ m : ℕ in atTop, ∀ r s : ℝ, 0 ≤ r → 1/(2*B) ≤ r * exp (σ/4*m) →
    exp (σ*m) ≤ s → 4 * k * (B^(m/L))^2 < δ*r*s

theorem tune {σ : ℝ} (q : Active P A δ) (hb : 2 ≤ B) (hs : 0 < σ) :
    ∃ c η ζ L, Tune k B δ σ c η ζ L ∧
      ∀ F N, RareTest P (warned A B c L F N) := by
  obtain ⟨L,hl,hL⟩ := duration hb hs
  have hp : 0 < B := by linarith
  obtain ⟨c,hc,hr⟩ := screen q hp hl
  obtain ⟨ζ,hz,ha,hv⟩ := tolerance hb hs hc
  refine ⟨c,1/(2*(1+B)),ζ,L,⟨hc,by positivity,?_,hz,ha,hv,
    absorb k hp hs q.rich.pos hL⟩,hr⟩
  field_simp
  linarith

end PMix.Window.Gate
