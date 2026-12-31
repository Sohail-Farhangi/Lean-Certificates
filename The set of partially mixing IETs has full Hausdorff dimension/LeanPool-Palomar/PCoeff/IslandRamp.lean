module

public import PCoeff.IslandFree
public import PCoeff.GateBounds
public import PCoeff.GateMove

/-! # A growing prefix can be chosen in advance for each overlap size -/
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

open PMix.Window.Gate
variable {ι : Type} {g : ι → β} {w : ℕ → ι} {L l : ℕ} {σ c ζ : ℝ}


def Ramp (M : ℤ → Square k) (Q : ℕ → ℕ) (σ : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ i, m ≤ 2*Q i →
    ∃ l ≤ m, exp (σ*m) ≤ second (chain (fun j ↦ M (-(Q i:ℤ)+j)) l)

theorem design (T : Layout Q P K) (hr : Ramp (A ∘ Y) Q σ) :
    ∃ F : ℕ → ℕ → Square k, ∃ N : ℕ → ℕ → ℕ,
      (∀ i, F (P i) = future Y A Q i) ∧ ∀ᶠ m : ℕ in atTop, ∀ i, m ≤ 2*Q i →
        N (P i) m ≤ m ∧ exp (σ*m) ≤ second (chain (F (P i)) (N (P i) m)) := by
  have hi : StrictMono P := by
    intro i j hij
    have := T.apart i j hij
    have := T.long i
    omega
  let F := future Y A Q ∘ Function.invFun P
  have hf (i) : F (P i) = future Y A Q i := by
    exact congrArg (future Y A Q) (Function.leftInverse_invFun hi.injective i)
  let G (e m l : ℕ) := l ≤ m ∧ exp (σ*m) ≤ second (chain (F e) l)
  let N (e m : ℕ) := if h : ∃ l, G e m l then h.choose else 0
  refine ⟨F,N,hf,?_⟩
  filter_upwards [hr] with m hm i hi'
  have hx : ∃ l, G (P i) m l := by
    unfold G
    rw [hf]
    exact hm i hi'
  change G _ _ (N _ _)
  unfold N
  rw [dite_eq_left hx]
  exact hx.choose_spec

end Islands

end PMix.Fixed
