module

public import PCoeff.Flags

/-! # A flag can only increase; its increment is the winner height -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem flag_step (h : Cuts p q e x y) (i : Fin k) :
    up q y i = up p x i +
      (if e.side = Side.bottom ∧ i = e.loser then height p x e.winner else 0) ∧
    dn q y i = dn p x i +
      (if e.side = Side.top ∧ i = e.loser then height p x e.winner else 0) := by
  have hw := h.win i
  have ht := h.win_tail
  have hl := h.lose_tail
  have hm := h.moved
  by_cases he : i = e.loser
  · subst i
    cases hs : e.side <;>
      simp only [hs,Rows.winning,Rows.losing] at hw ht hl hm <;>
      simp [height_eq,up,dn,hw] <;> linarith only [ht,hl,hm]
  have hb := h.lose i he
  cases hs : e.side <;>
    simp only [hs,Rows.winning,Rows.losing] at hw hb <;>
    simp [he,up,dn,hw,hb]

theorem flags_inc (h : Cuts p q e x y) (hx : x ∈ cone p) (i : Fin k) :
    up p x i ≤ up q y i ∧ dn p x i ≤ dn q y i := by
  rw [(flag_step h i).1,(flag_step h i).2]
  exact ⟨le_add_of_nonneg_right (ite_nonneg (height_nn hx _) le_rfl),
    le_add_of_nonneg_right (ite_nonneg (height_nn hx _) le_rfl)⟩

theorem cone_step (h : Cuts p q e x y) (hx : x ∈ cone p) : y ∈ cone q :=
  ⟨fun i ↦ (hx.1 i).trans (flags_inc h hx i).1,
    fun i ↦ (hx.2 i).trans (flags_inc h hx i).2⟩

theorem cone_walk (h : Walk p l q) (hp : p.Valid)
    (hx : product ℝ l *ᵥ y ∈ cone p) : y ∈ cone q := by
  induction h with
  | nil => simpa [product] using hx
  | @cons p r q e l he _ ih =>
    change (e.matrix ℝ * product ℝ l) *ᵥ y ∈ cone p at hx
    rw [← mulVec_mulVec] at hx
    exact ih (he.valid hp) (cone_step (signed he hp _) hx)

end Suspend

end PMix.Fixed
