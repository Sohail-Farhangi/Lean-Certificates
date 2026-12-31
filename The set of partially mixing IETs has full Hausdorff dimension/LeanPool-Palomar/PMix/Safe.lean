module

public import PMix.FreeCuts

/-! # At every interior base point the past or the future is regular -/
@[expose] public section
noncomputable section
open PMix.Rauzy Set Filter
open scoped Topology
namespace PMix.Cuts

variable {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ} {t : ℝ}

def Ahead (p : Rows (Fin d)) (x : Fin d → ℝ) (t : ℝ) :=
    ∀ m : ℕ, ¬ ∃ j, (p.iet x)^[m] t = position p.top x j

def Behind (p : Rows (Fin d)) (x : Fin d → ℝ) (t : ℝ) :=
  ∀ b ∈ base x, 0 < b → (∃ j, b = position p.bottom x j) →
    ∀ m : ℕ, (p.iet x)^[m] b ≠ t

theorem dichotomy (hf : FreeCuts p x) (t : ℝ) : Ahead p x t ∨ Behind p x t := by
  refine or_iff_not_imp_left.mpr ?_
  intro hn b hb hb' hc m hm
  unfold Ahead at hn
  push Not at hn
  obtain ⟨k,i,hi⟩ := hn
  exact hf b hb hb' hc (k+m) ⟨i,by rwa [Function.iterate_add_apply,hm]⟩

theorem Ahead.next (h : Ahead p x t) : Ahead p x (p.iet x t) :=
  fun m ↦ by rw [← Function.iterate_succ_apply]; exact h (m+1)

theorem Behind.prev (h : Behind p x (p.iet x t)) : Behind p x t := by
  intro b hb hb' hc m he
  apply h _ hb hb' hc (m+1)
  rw [Function.iterate_succ_apply',he]

theorem prev_exists (hp : p.Valid) (hx : ∀ i, 0 < x i) (ht : t ∈ base x) :
    ∃ i u, u ∈ piece p.top x i ∧ p.iet x u = t := by
  rw [base,← spanLen_full hp.2.1 (fun j ↦ (hp.2.2 j).2)] at ht
  obtain ⟨i,_,hi⟩ := piece_exists hp.2.1 ht
  have hu := piece_offset_iff.mp hi
  exact ⟨i,_,piece_offset p.top x i hu,by rw [hp.iet_offset hx i hu,add_sub_cancel]⟩

theorem pre_regular (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ht : t ∈ base x) (h₀ : 0 < t) (hr : Behind p x t) :
    ∃ i u, u ∈ Ioo (position p.top x i) (position p.top x i + x i) ∧
      p.iet x u = t ∧ u ∈ base x ∧ 0 < u ∧ Behind p x u := by
  obtain ⟨i,u,hu,rfl⟩ := prev_exists hp hx ht
  have h : position p.top x i < u := hu.1.lt_of_ne fun he ↦ by
    apply hr _ ht h₀ _ 0 rfl
    exact ⟨i, by rw [hp.iet_apply hx hu,← he,add_sub_cancel]⟩
  exact ⟨i,u,⟨h,hu.2⟩,rfl,piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i hu,
    (position_nonneg _ _ hx).trans_lt h,hr.prev⟩

end PMix.Cuts
