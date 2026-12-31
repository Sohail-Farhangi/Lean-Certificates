module

public import PMix.SeamLengths

/-! # Half-open rows and their parametrizations -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable (B : Board e n)



def abscissa (c : Fin (n+1) → ℝ) (p : Strip B.w) := c p.val.1 + p.val.2

structure Rows : Prop where
  left : ∀ x ∈ Ico 0 B.W, ∃! i, x ∈ Ico (B.L i) (B.L i + B.w i)
  right : ∀ x ∈ Ico 0 B.W, ∃! i, x ∈ Ico (B.R i) (B.R i + B.w i)
  leftEnd : B.L (Fin.last n) + B.w (Fin.last n) = B.W
  rightEnd : B.R 0 + B.w 0 = B.W
  down : ∀ i : Fin n, B.R i.castSucc = B.R i.succ + B.w i.succ

theorem pos (i : Fin (n+1)) : 0 < B.w i :=
  lt_trans (show (0:ℝ) < e from B.epos) (B.wide _)

theorem interval_equiv {c : Fin (n+1) → ℝ}
    (hi : ∀ p : Strip B.w, B.abscissa c p ∈ Ico 0 B.W)
    (h : ∀ x ∈ Ico 0 B.W, ∃! i, x ∈ Ico (c i) (c i + B.w i)) :
    Function.Bijective (fun p : Strip B.w ↦ (⟨B.abscissa c p,hi p⟩ : Ico 0 B.W)) := by
  have hs (p : Strip B.w) : B.abscissa c p ∈ Ico (c p.val.1) (c p.val.1 + B.w p.val.1) :=
    ⟨le_add_of_nonneg_right p.property.1,by unfold abscissa; linarith [p.property.2]⟩
  constructor
  · intro p q he
    have he' : B.abscissa c p = B.abscissa c q := congrArg Subtype.val he
    have hh := (h _ (hi p)).unique (hs p) (by rw [he']; exact hs q)
    apply Subtype.ext
    refine Prod.ext hh ?_
    rw [abscissa,abscissa,hh] at he'
    exact add_left_cancel he'
  intro x
  obtain ⟨i,hi',_⟩ := h _ x.property
  have hp : x.val - c i ∈ Ico 0 (B.w i) :=
    ⟨sub_nonneg.mpr hi'.1,by linarith [hi'.2]⟩
  exact ⟨⟨(i,x.val - c i),hp⟩,Subtype.ext (add_sub_cancel _ _)⟩

end Board
end PMix.Sectors
