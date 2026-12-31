module

public import PMix.FreeCoding
public import PMix.History
public import PMix.SelectedWindow

/-! # A dimensional lower bound on the regular parameters of a marked alphabet -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Window PMix.Tree PMix.SectionMap MeasureTheory
open scoped Matrix ENNReal
namespace PMix.Family
variable {n m : ℕ} (F : Family n m)

def initialHeight := (1 : Row (n+2)) ᵥ* F.initial

def parameter (ω : ℕ → Fin m) := project F.initial (F.S.code ω)

theorem normalized (ω : ℕ → Fin m) : Normalized (F.parameter ω) :=
  F.norm _ (F.S.code_mem_base ω)

def regularSet :=
  {x : Row (n+2) | ∃ δ, ∃ D : Settings F.A, ∃ ω : ℕ → Fin m,
    Regular D δ F.initialHeight ω ∧ x = F.parameter ω}

theorem regular_dim {δ : ℝ} (q : Qualified F.L.dictionary F.A F.initialHeight δ) :
    ENNReal.ofReal (n + 1 - F.loss) ≤ dimH F.regularSet := by
  obtain ⟨D,T,hT⟩ := q.regular_tests
  obtain ⟨ξ,hξ,hξ',he⟩ := choose_inflation T.hρ T.decay
  obtain ⟨L,hL⟩ := F.L.dictionary.windows_marked _ T.hC T.hρ
    (Real.one_lt_exp_iff.mpr hξ) he T.bad T.conditional
  let G := F.freeCoding hξ.le (T.bad L)
  have h := Avoidance.dimH_surviving hL G
  have hs : G.code '' (F.L.dictionary.marked (fun _ ↦ False) (T.bad L)).survivors ⊆
      simplex (n+2) := by
    rintro _ ⟨ω,_,rfl⟩
    exact F.H.simple (F.S.code_mem_base ω)
  rw [← dimH_project F.inv F.col hs] at h
  have hg : G.b / G.a ≤ F.loss :=
    div_le_div_of_nonneg_right (add_le_add_left hξ'.le _) F.ha.le
  refine (ENNReal.ofReal_le_ofReal (sub_le_sub_left hg _)).trans (h.trans (dimH_mono ?_))
  rintro _ ⟨_,⟨ω,hω,rfl⟩,rfl⟩
  exact ⟨δ,D,ω,hT L ω hω,rfl⟩

end PMix.Family
