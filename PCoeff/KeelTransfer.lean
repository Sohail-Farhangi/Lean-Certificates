module

public import PCoeff.KeelMute

/-! # A transverse change of coordinates omits an unvisited overlapping column -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}


theorem side (hn : B.Nodup) (hf : ∀ i, i ∈ B) (hx : ∀ i, 0 < x i)
    (ha : a ∈ piece B x i) (hi : i ≠ l) :
    vector (prior i B) l = 0 ∧ a < position B x l ∨
    vector (prior i B) l = 1 ∧ position B x l + x l ≤ a := by
  rw [Barrier.prior_check hn hf hx]
  have hm : a ∉ piece B x l := fun h ↦ hi (piece_unique hx ha h (hf i) (hf l))
  change a ∈ Ico (position B x i) (position B x i + x i) at ha
  rcases lt_or_ge a (position B x l) with h|h
  · exact Or.inl ⟨ite_eq_right (ha.1.trans_lt h).not_gt,h⟩
  have h' : position B x l + x l ≤ a := le_of_not_gt fun h' ↦ hm ⟨h,h'⟩
  have hl : position B x l < position B x i := by
    by_contra! he
    have hb : position B x l ∈ piece B x i := ⟨he,h.trans_lt ha.2⟩
    exact hi (piece_unique hx hb
      (show position B x l ∈ piece B x l from ⟨le_rfl,lt_add_of_pos_right _ (hx _)⟩)
      (hf i) (hf l))
  exact Or.inr ⟨ite_eq_left hl,h'⟩

theorem transverse (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hg : |p.jump x l| ≤ x l) (hi : i ≠ l) (hj : j ≠ l)
    (ha : a ∈ piece p.bottom x i) (hb : a ∈ piece p.top x j) :
    vector (prior i p.bottom) l = vector (prior j p.top) l := by
  change |position p.bottom x l - position p.top x l| ≤ x l at hg
  obtain ⟨h₁,h₂⟩ := abs_le.mp hg
  rcases side hp.2.1 (fun i ↦ (hp.2.2 i).2) hx ha hi with ⟨hm,hr⟩|⟨hm,hr⟩ <;>
    rcases side hp.1 (fun i ↦ (hp.2.2 i).1) hx hb hj with ⟨hn,hs⟩|⟨hn,hs⟩ <;>
      linarith only [hm,hn,hr,hs,h₁,h₂]

theorem transfer (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hg : |p.jump x l| ≤ x l) (hi : i ≠ l) (hj : j ≠ l)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (he : R p x i + u = L p x j + v) : Mute x l (v-u) := by
  have ha : R p x i+u ∈ piece p.bottom x i :=
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
  have hb : R p x i+u ∈ piece p.top x j := by rw [he]; exact cell_piece hv
  refine ⟨vector (prior i p.bottom)-vector (prior j p.top),
    (vector_grid _).sub (vector_grid _),?_,?_⟩
  · rw [Pi.sub_apply,transverse hp hx hg hi hj ha hb,sub_self]
  rw [dotProduct_sub,prior_span,prior_span]
  unfold R L at he
  linarith only [he]

end Keel
end Riding
end Defect
end PMix.Fixed
