module

public import PCoeff.RankEvolve
public import PCoeff.RankSpread

/-! # Passing reference spacing to a route with the same visits -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}


theorem spacing {D E : Fin (n+1) → Fin k} (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hP : March (p.iet x) P d) (hQ : March (p.iet x) Q d)
    (ha : ∀ i, P i ∈ piece p.top x (D i)) (hb : ∀ i, Q i ∈ piece p.top x (E i))
    (hc : Same D E) (hg : Gap P a) (hd : 0 ≤ d) (hl : d < a) : Gap Q (a-d) := by
  obtain ⟨σ,hσ⟩ := sorted P Q
  have h' : ∀ i, (Q ∘ σ) i ∈ piece p.top x (D i) := by
    have he := alignPieces hp hx (hg.inj (hd.trans_lt hl)) ha
      (B':=E ∘ σ) (fun i ↦ hb (σ i)) hσ (hc.permute σ)
    rw [he]
    exact fun i ↦ hb (σ i)
  have hr := hP.ranks hg hd hl hQ hσ (aligned_out hp hx ha h' hσ)
  have hh := disperse hg (shifts (R:=Q ∘ σ) hP hr (fun i ↦ step_diff hp hx (ha i) (h' i)))
  intro i j hij
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    hh (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)

end Rank

end Hinge

end Prism
end PMix.Fixed
