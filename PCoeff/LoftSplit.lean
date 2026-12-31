module

public import PCoeff.LoftPW
public import PCoeff.LoftFlip

/-! # Splitting the reversal and computing its quadratic value -/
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

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}

namespace Reflected
variable {L R : List (Fin k)} {j : Fin k}


theorem pw_split (hp : p.Valid) (hr : p.bottom = p.top.reverse) :
    Split p (pw p.top) := by
  refine ⟨?_,pw_diag hp,pw_integer _⟩
  ext i j
  rw [Matrix.sub_apply,transpose_apply,pw_entry,pw_entry,basis_form,height_eq,Suspend.up,dn,hr]
  have h₀ := flip hp.1 (hp.2.2 j).1 (Pi.single i 1)
  rw [spanLen_full hp.1 (fun o ↦ (hp.2.2 o).1)] at h₀
  have h₁ := order_pair p.top hp.1 (hp.2.2 i).1 (hp.2.2 j).1
  by_cases he : i = j
  · subst j
    simp at h₀ h₁
    linarith
  simp [Pi.single_eq_of_ne (Ne.symm he)] at h₀
  rw [ite_eq_right he] at h₁
  linarith

end Reflected
end Loft
end Relay
end RankBand
end PMix.Fixed
