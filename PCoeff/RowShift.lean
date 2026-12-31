module

public import PCoeff.RowPlaced

/-! # Small right shifts preserve a prescribed finite word -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc


theorem small (ht : 0 < t) : ∀ᶠ u in 𝓝[>] (0:ℝ), u < t :=
  (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds

theorem small_pos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin

theorem shifted (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hf : follows p x U a b) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), follows p x U (a+u) (b+u) ∧
      ∀ j ≤ U.length, (p.iet x)^[j] (a+u) = (p.iet x)^[j] a + u := by
  induction U generalizing a with
  | nil =>
    have he : a = b := hf
    subst b
    exact Eventually.of_forall fun u ↦ ⟨rfl,fun j hj ↦ by simp at hj; simp [hj]⟩
  | cons i U ih =>
    filter_upwards [ih hf.2,small_pos,small (sub_pos.mpr hf.1.2)] with u hu h₁ h₂
    have ha : a+u ∈ piece p.top x i :=
      ⟨hf.1.1.trans (le_add_of_nonneg_right h₁.le),by linarith only [h₂]⟩
    have he : p.iet x (a+u) = p.iet x a + u := by
      rw [hp.iet_apply hx ha,hp.iet_apply hx hf.1]
      ring
    refine ⟨⟨ha,by rw [he]; exact hu.1⟩,?_⟩
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      rw [Function.iterate_succ_apply,he,Function.iterate_succ_apply]
      exact hu.2 j (Nat.le_of_succ_le_succ hj)

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
