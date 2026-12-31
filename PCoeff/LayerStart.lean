module

public import PCoeff.LayerPath
public import PCoeff.LayerNet

/-! # Reading one whole cycle from the only possible break -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


theorem turn (hP : March T P d) (hg : Gap P a)
    (he : ∀ i, T (R i) - T (P i) = R i - P i)
    (hr : ∀ i, T (R i) ≤ R (finRotate _ i) ∧
      (R (finRotate _ i) ∉ Icc (c-b) c → T (R i) = R (finRotate _ i)))
    (hl : b+d < a) {o : Fin (n+1)} (ho : R o = c) :
    ∃ σ : Equiv.Perm (Fin (n+1)), (R ∘ σ) 0 = c ∧ March T (R ∘ σ) d := by
  have hR := disperse hg (shifts hP (fun i ↦ (hr i).1) he)
  let σ := Equiv.addLeft o
  have h₀ : σ 0 = o := add_zero _
  refine ⟨σ,by simp only [Function.comp_apply,h₀,ho],?_⟩
  apply last_step (P:=P ∘ σ)
  · change ∑ i, T (P (σ i)) = ∑ i, P (σ i) - d
    rw [Equiv.sum_comp σ (fun i ↦ T (P i)),Equiv.sum_comp σ P]
    exact hP.sum
  · exact fun i ↦ he (σ i)
  intro i
  have hh : finRotate _ (σ i.castSucc) = σ i.succ := by
    change finRotate _ (o+i.castSucc) = o+i.succ
    rw [← following i,finRotate_apply,finRotate_apply,add_assoc]
  have h₁ := (hr (σ i.castSucc)).2
  rw [hh] at h₁
  apply h₁
  intro ht
  have hn : σ i.succ ≠ o := h₀ ▸ σ.injective.ne (Fin.succ_ne_zero i)
  have hm := hR _ _ hn
  rw [ho,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hm
  linarith only [hm,ht.1,hl]

end Rank

end Hinge

end Prism
end PMix.Fixed
