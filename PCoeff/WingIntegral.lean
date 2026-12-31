module

public import PCoeff.WingJoin
public import PCoeff.ThreadGrid

/-! # Integral columns under an arbitrary intervening word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

theorem all_growth (S : Shining π) :
    ∃ δ : ℝ, Lineage.Growth (op S) δ := by
  obtain ⟨δ,hd,_,ha⟩ := S.base.spread S.cut S.standard.1 S.lit S.four
  exact ⟨δ,S.base.bundle_growth S.cut S.standard.1 S.lit S.four hd ha id⟩

theorem prod_adm (Y : ℤ → Box S) (s : ℤ) (m : ℕ) :
    ∃ δ, Admissible δ (prod Y s m) := by
  obtain ⟨δ,hδ⟩ := all_growth S
  exact ⟨δ,Admissible.words hδ.adm _⟩

theorem prod_grid (Y : ℤ → Box S) (s : ℤ) (m : ℕ) (hg : Grid v) (hv : v ≠ 0) :
    Grid (prod Y s m *ᵥ v) ∧ prod Y s m *ᵥ v ≠ 0 := by
  have hl : ∀ i, LatticeAction (op S i) :=
    S.base.bundle_lattice S.cut S.standard.1 id
  obtain ⟨_,ha⟩ := prod_adm Y s m
  exact ⟨grid_column (LatticeAction.words hl _) hg,column_ne ha.unit hv⟩

end Wings

end Thread

end PMix.Fixed
