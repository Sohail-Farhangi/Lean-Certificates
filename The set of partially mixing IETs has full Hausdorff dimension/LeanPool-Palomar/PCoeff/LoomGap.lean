module

public import PCoeff.LoomEmpty

/-! # No other visit to a closing interval bracketed by a reference orbit -/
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


theorem inside_gap (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hP : March (p.iet x) P d) (hL : March (p.iet x) L b) (hd : 0 ≤ d) (ho : 0 < b)
    (hg : Gap P a) (hh : d < a) (hv : Vacant P (L 0) b)
    (h₁ : ∃ i, P i < L 0-b) (h₂ : ∃ j, L 0 ≤ P j)
    (hk : height p (vector (List.ofFn J)) = height p (vector (List.ofFn I))) :
    ∀ i : Fin (m+1), i ≠ 0 → L i ∉ Icc (L 0-b) (L 0) := by
  obtain ⟨i,j,h,hi,hj⟩ := bracket (hg.inj (hd.trans_lt hh)) hv h₁ h₂ ho
  obtain ⟨s,hs⟩ := span hp hx ha hb hP hL hd ho.le hg hh hv (c:=1) (by rwa [one_smul])
  have he : scan L (P j) - scan L (P i) = 1 := by
    rw [hs,hs,one_mul,one_mul,add_sub_add_right_eq_sub,section_count h]
  exact fun _ hi' ↦ lone ho hi hj he hi'

end Thread

end Hinge

end Prism
end PMix.Fixed
