module

public import PCoeff.DeckRead

/-! # Removing ambiguity by remembering the short and long positions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

def tag : ι ⊕ η → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

theorem tag_len {i j : ι ⊕ η} (h : tag i = tag j) :
    (D.item i).len = (D.item j).len := by
  cases i <;> cases j <;> first | rfl | contradiction

theorem tag_eq {i j : ι ⊕ η} (h : tag i = tag j)
    (he : List.ofFn (D.item i).word = List.ofFn (D.item j).word) : i = j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (D.F.inj (List.ofFn_injective he))
    | inr j => contradiction
  | inr i =>
    cases j with
    | inl j => contradiction
    | inr j => exact congrArg Sum.inr (D.H.inj (List.ofFn_injective he))

theorem parse {v w : List (ι ⊕ η)} (h : v.map tag = w.map tag) :
    D.depth v = D.depth w ∧ (D.unwrap v = D.unwrap w → v = w) := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons i v ih =>
    cases w with
    | nil => simp at h
    | cons j w =>
      obtain ⟨hi,hv⟩ := List.cons.inj h
      have ht := D.tag_len hi
      obtain ⟨hd,hq⟩ := ih hv
      refine ⟨by rw [depth,depth,ht,hd],?_⟩
      simp only [unwrap,List.flatMap_cons]
      intro he
      obtain ⟨hj,hw⟩ := List.append_inj he (by rw [List.length_ofFn,List.length_ofFn,ht])
      rw [D.tag_eq hi hj,hq hw]

end Pack

end Deck

end PMix.Fixed
