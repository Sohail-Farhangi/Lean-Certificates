module

public import PCoeff.LoomScan

/-! # The reference closing interval has zero flux of other visits -/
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


theorem march_flux (h : March T P d) (f : ℝ → ℝ) :
    ∑ i, (f (T (P i)) - f (P i)) = f (P 0-d) - f (P 0) := by
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i ↦ f (P i)),h.2]
  simp_rw [h.1]
  ring

theorem area_zero (hp : p.Valid) (z : Fin k → ℝ) : height p z ⬝ᵥ z = 0 := by
  have he : height p z ⬝ᵥ z = -(height p z ⬝ᵥ z) := by
    rw [← applied]
    conv_lhs => rw [← dotProduct_mulVec,← vecMul_transpose,skew hp,vecMul_neg,
      dotProduct_neg,dotProduct_comm]
  linarith only [he]

theorem flux (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hP : March (p.iet x) P d) (hL : March (p.iet x) L b) (ho : 0 ≤ b)
    (hv : Vacant (p.iet x ∘ P) (L 0) b)
    (hk : height p (vector (List.ofFn J)) = c • height p (vector (List.ofFn I))) :
    scan L (P 0-d) = scan L (P 0) := by
  apply sub_eq_zero.mp
  rw [← march_flux hP (scan L)]
  have he := fun i ↦ flow_scan hp hx hb (ha i) hL ho (hv i)
  simp_rw [he]
  rw [Finset.sum_neg_distrib,hk]
  have hh := tally_eq (List.ofFn I) (c • height p (vector (List.ofFn I)))
  rw [smul_dotProduct,area_zero hp,smul_zero,List.map_ofFn,List.sum_ofFn] at hh
  exact neg_eq_zero.mpr hh.symm

end Thread

end Hinge

end Prism
end PMix.Fixed
