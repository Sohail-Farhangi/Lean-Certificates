module

public import PMix.FigureRight
public import PMix.FigureCountable

/-! # A layout of the given widths and heights -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set
open Filter
open scoped Matrix Topology

variable {n : ℕ} {w r : Fin (n+1) → ℝ}

structure Layout (w r : Fin (n+1) → ℝ) where
  many : 3 ≤ n
  odd : Odd n
  pos : ∀ i, 0 < w i
  order : ∀ i j, i < j → j < Fin.last n → w j < w i
  a : ℕ → ℝ
  D : ℝ
  vert : Vertices r a
  band : Roof.Room (n+1) a D
  indep : Independent r

namespace Layout
variable (L : Layout w r)

def good (e : ℝ) := 0 < e ∧ e < L.D / 16 ∧ (∀ i, e < w i) ∧
  ∀ i j, i < j → j < Fin.last n → w j + e < w i

theorem small : ∃ e, L.good e := by
  have hw : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, e < w i :=
    eventually_all.mpr fun i ↦ by
      filter_upwards [Ioo_mem_nhdsGT (L.pos i)] with _ h using h.2
  have hg : ∀ᶠ e : ℝ in 𝓝[>] 0,
      ∀ i j, i < j → j < Fin.last n → w j + e < w i := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases h : i < j ∧ j < Fin.last n
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (L.order i j h.1 h.2))] with e he
      intro _ _
      linarith [he.2]
    exact Eventually.of_forall fun _ hi hj ↦ (h ⟨hi,hj⟩).elim
  obtain ⟨e,he,hwe,hge⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Ioo 0 (L.D/16) from
    Ioo_mem_nhdsGT (div_pos L.band.pos (by norm_num))).and (hw.and hg)).exists
  exact ⟨e,he.1,he.2,hwe,hge⟩

def ε := L.small.choose

theorem good_ε : L.good L.ε := L.small.choose_spec

end Layout
end PMix.Reversal.Figure
