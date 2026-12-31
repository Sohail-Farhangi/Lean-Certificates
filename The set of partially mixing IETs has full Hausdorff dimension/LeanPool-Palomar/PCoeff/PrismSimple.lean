module

public import PCoeff.ClockLevels
public import PCoeff.Axis

/-! # Height functions and genuine starting orders -/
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


def Simple (p : Rows (Fin k)) :=
  ∀ i j : Fin k, (∀ z, height p z i = height p z j) → i = j

theorem consecutive (σ : Equiv.Perm (Fin k)) (x : Fin k → ℝ)
    (h : i.val + 1 = j.val) :
    position ((List.finRange k).map σ) x (σ i) + x (σ i) =
      position ((List.finRange k).map σ) x (σ j) := by
  have hpos := position_eq_cut (1 : Equiv.Perm (Fin k)) (x ∘ σ)
    (List.nodup_finRange k) (fun a ↦ List.mem_finRange a)
    (List.sortedLT_finRange k).pairwise
  rw [index_position,index_position,hpos,hpos]
  exact cut_next 1 _ h

theorem no_pair (hs : Simple p) {σ τ : Equiv.Perm (Fin k)}
    (ht : (List.finRange k).map σ = p.top)
    (hb : (List.finRange k).map τ = p.bottom)
    (h : i.val + 1 = j.val) :
    (τ.symm (σ i)).val + 1 ≠ (τ.symm (σ j)).val := by
  intro hh
  have he : σ i = σ j := by
    apply hs
    intro y
    have h₁ := consecutive σ y h
    have h₂ := consecutive τ y hh
    rw [ht] at h₁
    rw [hb,τ.apply_symm_apply,τ.apply_symm_apply] at h₂
    simp only [height_eq,Suspend.up,dn]
    linarith only [h₁,h₂]
  have := σ.injective he
  subst j
  omega

end Prism
end PMix.Fixed
