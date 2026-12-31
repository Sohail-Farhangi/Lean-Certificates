module

public import PCoeff.PrismAction
public import PCoeff.PrismStar

/-! # The complete reversal has distinct heights on its whole Rauzy class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Pairs

variable {e : Arrow (Fin k)}

theorem at_cut (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    cut π (Pi.single i 1) j = if π i < π j then 1 else 0 := by
  simp [cut,Pi.single_apply]

theorem initial_form (π : Equiv.Perm (Fin k)) (i j : Fin k) :
    form (initial π) i j = (if i < j then 1 else 0) - (if π i < π j then 1 else 0) := by
  have hp := valid π
  have hb : (initial π).bottom.Pairwise (fun i j ↦ π i < π j) := by
    change ((List.finRange k).map π.symm).Pairwise _
    rw [List.pairwise_map]
    simpa using (List.sortedLT_finRange k).pairwise
  rw [basis_form,height_eq,Suspend.up,dn,
    position_eq_cut 1 _ hp.1 (fun a ↦ (hp.2.2 a).1) (List.sortedLT_finRange k).pairwise,
    position_eq_cut π _ hp.2.1 (fun a ↦ (hp.2.2 a).2) hb]
  rw [at_cut,at_cut]
  rfl

theorem star (k : ℕ) : Star (initial (Fin.revPerm (n := k))) := by
  intro i j
  rw [initial_form]
  rcases lt_trichotomy i j with hi | he | hj
  · simp [hi,hi.ne,hi.not_gt]
  · simp [he]
  simp [hj,Ne.symm hj.ne,hj.not_gt]

theorem Net.transport (h : Walk p l q) (hp : p.Valid) (N : Net p) :
    Nonempty (Net q) := by
  induction h with
  | nil => exact ⟨N⟩
  | cons he _ ih => exact ih (he.valid hp) (N.advance hp he)

theorem reversal (hk : 4 ≤ k) : Solitary (initial (Fin.revPerm (n := k))) := by
  rintro q ⟨l,h⟩
  obtain ⟨N⟩ := (starNet (star k)).transport h (valid _)
  exact N.simple hk

end Pairs
end Prism
end PMix.Fixed
