module

public import PCoeff.WingDecode
public import PCoeff.WingRange
public import PCoeff.ClaspBuild

/-! # Restricting to the finite range of a joined history -/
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

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}


def letter (Y : ℤ → Box S) (s : ℤ) : Set.range Y := ⟨Y s,s,rfl⟩

def restricted (Y : ℤ → Box S) (z : Set.range Y) := op S z.val

theorem restrict_eq (Y : ℤ → Box S) (s : ℤ) (m : ℕ) :
    prod Y s m = multiply (restricted Y) (word (fun i ↦ letter Y (s+i)) m) := by
  unfold prod clip
  induction m with
  | zero => rfl
  | succ m ih => rw [word,word,multiply_append,multiply_append,ih]; rfl

theorem restrict_growth (Y : ℤ → Box S) :
    ∃ δ : ℝ, Lineage.Growth (restricted Y) δ := by
  obtain ⟨δ,ha⟩ := all_growth S
  exact ⟨δ,ha.pos,ha.dim,fun i ↦ ha.adm i.val,fun i ↦ ha.grows i.val⟩

theorem bounded (h : W.Joined Y) :
    ∃ V : ℝ, 2 ≤ V ∧ ∀ (s : ℤ) (m : ℕ), Stretch (V^m) (prod Y s m) := by
  let _ := (W.finite_range h).fintype
  obtain ⟨_,ha⟩ := restrict_growth Y
  obtain ⟨V,hv,hb⟩ := stretch_exists ha.adm
  refine ⟨V,hv,fun s m ↦ ?_⟩
  rw [restrict_eq]
  simpa only [length_word] using Stretch.words ha.adm hb (word (fun i ↦ letter Y (s+i)) m)

end Wings

end Thread

end PMix.Fixed
