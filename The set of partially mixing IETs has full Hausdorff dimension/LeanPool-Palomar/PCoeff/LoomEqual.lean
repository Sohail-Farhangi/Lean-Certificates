module

public import PCoeff.LoomOne
public import PCoeff.LoomTwo

/-! # Disjoint compatible orbits in the same absolute class have equal visits -/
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


theorem equal (hr : Standard r) (hs : Solitary r) (h : Reach r p)
    (hz : ∀ o, 0 < height p z o) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hy : Function.Injective (Sum.elim P L))
    (he : ∀ i j, p.iet x (Sum.elim P L i) ≤ p.iet x (Sum.elim P L j) →
      Sum.elim P L ((Equiv.sumCongr (finRotate _) (finRotate _)) i) ≤
        Sum.elim P L ((Equiv.sumCongr (finRotate _) (finRotate _)) j))
    (hk : height p (vector (List.ofFn I) - vector (List.ofFn J)) = 0) :
    vector (List.ofFn I) = vector (List.ofFn J) := by
  have hp := h.valid hr.1
  have hf := single hp hx ha (fun a b hh ↦ Sum.inl.inj (@hy (.inl a) (.inl b) hh))
    (fun i j ↦ he (.inl i) (.inl j))
  have hg := single hp hx hb (fun a b hh ↦ Sum.inr.inj (@hy (.inr a) (.inr b) hh))
    (fun i j ↦ he (.inr i) (.inr j))
  obtain ⟨hc,hd⟩ := colors (P:=P) (L:=L) (I:=I) (J:=J)
  rw [← hc,← hd]
  exact unique hr hs h hz (joined hp hx ha hb hy he) (hc.symm ▸ hf) (hd.symm ▸ hg)
    (by rw [hc,hd]; exact hk)

end Thread

end Hinge

end Prism
end PMix.Fixed
