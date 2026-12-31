module

public import PCoeff.CordFirst
public import PCoeff.CordCut

/-! # Extracting a primitive prefix by signed path counts -/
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

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}

variable {B' : Fin (m+1) → ℝ} {δ : ℝ}


theorem extract (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hb : ∀ i, L i ∈ piece p.top x (J i))
    (hP : March (p.iet x) P d) (hL : March (p.iet x) L b) (hd : 0 < d) (ho : 0 < b)
    (hg : Gap P a) (hh : d < a) (hv : Vacant P (L 0) b)
    (hn : ∀ j, L j ≠ P 0-d) (he : ∀ i j, P i ≠ L j)
    (h₁ : P 0 < L 0-b) (h₂ : ∃ j, L 0 ≤ P j)
    (hk : height p (vector (List.ofFn J)) = c • height p (vector (List.ofFn I))) :
    ∃ r : ℕ, 0 < r ∧ height p (vector ((List.ofFn J).take r) - vector (List.ofFn I)) = 0 := by
  have h := first_drop hp hx ha hb hP hL hd ho hv h₁ hn hk
  have ht := hg.inj (hd.trans hh)
  have hl := h.inj hL ho
  have hy : Function.Injective (Sum.elim P L) := by
    rintro (i|i) (j|j) hu
    · exact congrArg _ (ht hu)
    · exact (he i j hu).elim
    · exact (he j i hu.symm).elim
    exact congrArg _ (hl hu)
  obtain ⟨s,hs⟩ := span hp hx ha hb hP hL hd.le ho.le hg hh hv hk
  obtain ⟨h₃,h₄⟩ := between ht hv ⟨0,h₁⟩ h₂ ho he hs
  obtain ⟨r,hr,hg'⟩ := cut_at J _ (h.dec hL)
  refine ⟨r,hr,?_⟩
  rw [← hg']
  exact layer hp hx ha hb hy hk hs h₃ h₄ (fun j ↦ h.dec hL (Fin.zero_le j))

end Thread

end Hinge

end Prism
end PMix.Fixed
