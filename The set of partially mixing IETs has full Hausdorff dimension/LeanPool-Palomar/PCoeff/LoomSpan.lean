module

public import PCoeff.LoomScan

/-! # The two cumulative counts differ by a constant on reference points -/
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

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}


theorem zero_span (hP : March T P d) (hg : Gap P a) (hh : d < a)
    (i : Fin n) : T (P i.castSucc) ∉ Ico (P 0-d) (P 0) := by
  rw [hP.1]
  intro g
  have hh' := hg _ _ (Fin.succ_ne_zero i)
  rw [abs_of_nonpos (sub_nonpos.mpr g.2.le)] at hh'
  linarith only [hh',g.1,hh]

theorem span (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hP : March (p.iet x) P d) (hL : March (p.iet x) L b) (hd : 0 ≤ d) (ho : 0 ≤ b)
    (hg : Gap P a) (hh : d < a) (hv : Vacant P (L 0) b)
    (hk : height p (vector (List.ofFn J)) = c • height p (vector (List.ofFn I))) :
    ∃ s, ∀ i, scan L (P i) = c * scan P (P i) + s := by
  refine ⟨scan L (P 0) - c * scan P (P 0),fun i ↦ ?_⟩
  induction i using Fin.induction with
  | zero => ring
  | succ i ih =>
    have h₁ := flow_scan hp hx ha (ha i.castSucc) hP hd (zero_span hP hg hh i)
    have h₂ := flow_scan hp hx hb (ha i.castSucc) hL ho (by rw [hP.1]; exact hv _)
    rw [hP.1] at h₁ h₂
    rw [hk,Pi.smul_apply,smul_eq_mul] at h₂
    linarith only [congrArg (c * ·) h₁,h₂,ih]

end Thread

end Hinge

end Prism
end PMix.Fixed
