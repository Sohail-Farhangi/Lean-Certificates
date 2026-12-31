module

public import PCoeff.LayerRoll
public import PCoeff.LayerRanks

/-! # Ordering the images of all copies simultaneously -/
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


theorem post (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hP : March (p.iet x) P d) (hg : Gap P a) (hd : 0 < d) (ho : d < a) (hl : m*d < a)
    (ha : ∀ i, P i ∈ piece p.top x (D i))
    (hb : ∀ i, L i ∈ piece p.top x (D (φ i).1))
    (hc : Aligned (stamp φ P d) L) :
    Aligned (stamp φ P d ∘ roll φ) (p.iet x ∘ L) := by
  intro i j hij
  change p.iet x (L i) ≤ p.iet x (L j)
  have ht := position_order hP hg hd ho hl hij
  by_cases he : D (φ i).1 = D (φ j).1
  · rw [hp.iet_apply hx (hb i),hp.iet_apply hx (hb j),he]
    apply add_le_add_left
    apply hc
    rcases ht with h|h
    · exact h.2
    rw [hp.iet_apply hx (ha _),hp.iet_apply hx (ha _),he] at h
    exact stamp_lt hg hd hl (lt_of_add_lt_add_right h)
  have h₁ : p.iet x (P (φ i).1) < p.iet x (P (φ j).1) :=
    ht.resolve_left (fun h ↦ he (congrArg D h.1))
  have hh := ordered hp.2.1 hx (hp.2.2 _).2 (hp.2.2 _).2 he
    (arrives hp hx (ha _)) (arrives hp hx (ha _)) h₁.le
  exact (arrives hp hx (hb i)).2.le.trans (hh.trans (arrives hp hx (hb j)).1)

end Rank

end Hinge

end Prism
end PMix.Fixed
