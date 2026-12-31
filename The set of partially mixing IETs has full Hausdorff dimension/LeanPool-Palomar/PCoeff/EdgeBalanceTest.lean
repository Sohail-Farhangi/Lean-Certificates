module

public import PCoeff.CentralFlags
public import PCoeff.EdgeJump

/-! # A standard order has a test roof constant on all interior letters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


def Balanced (p : Rows (Fin k)) (i j : Fin k) :=
  ∃ z : Fin k → ℝ, (∀ l, 0 < height p z l) ∧ height p z i = height p z j

variable {α β : Fin k}

theorem balanced (hp : p.Valid) (hne : α ≠ β)
    (ht : p.top = α :: (u ++ [β])) (hb : p.bottom = β :: (w ++ [α]))
    (hi : i ≠ α) (hi' : i ≠ β) (hj : j ≠ α) (hj' : j ≠ β) : Balanced p i j := by
  have hu (i : Fin k) (hi : i ≠ α) : Suspend.up p (centre α β) i = 1 := by
    have hm := (hp.2.2 i).1
    have hn := hp.1
    rw [ht] at hm hn
    rw [Suspend.up,ht,off_head hn hm hi (fun j h₁ h₂ ↦ by simp [centre,h₁,h₂])]
    simp [centre]
  have hd (i : Fin k) (hi : i ≠ β) : dn p (centre α β) i = 1 := by
    have hm := (hp.2.2 i).2
    have hn := hp.2.1
    rw [hb] at hm hn
    rw [dn,hb,off_head hn hm hi (fun j h₁ h₂ ↦ by simp [centre,h₁,h₂])]
    simp [centre,hne.symm]
  refine ⟨centre α β,fun l ↦ ?_,?_⟩
  · rw [height_eq]
    by_cases h : l = α
    · subst l; rw [hd _ hne]; simp [Suspend.up,ht,position]
    rw [hu _ h]
    by_cases h' : l = β
    · subst l; simp [dn,hb,position]
    rw [hd _ h']; norm_num
  rw [height_eq,height_eq,hu _ hi,hu _ hj,hd _ hi',hd _ hj']

end Edge

end PMix.Fixed
