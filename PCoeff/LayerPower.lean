module

public import PCoeff.LayerStart
public import PCoeff.LayerSort

/-! # Extracting a primitive return from a multiple of its visits -/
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


theorem reduce (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hP : March (p.iet x) P d) (hg : Gap P a) (hd : 0 < d) (hb : 0 < m)
    (hl : m*d+d < a) (ha : ∀ i, P i ∈ piece p.top x (D i))
    (hf : follows p x U t (t - m*d))
    (hv : vector U = (m:ℝ) • vector (List.ofFn D)) :
    ∃ V, V ≠ [] ∧ follows p x V t (t-d) ∧ vector V = vector (List.ofFn D) := by
  have h₁ : 0 ≤ (m:ℝ)*d := by positivity
  have h₂ : U.length = (n+1)*m := by
    apply Nat.cast_injective (R:=ℝ)
    rw [← Ink.total,hv]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,Ink.total,List.length_ofFn,
      Nat.cast_mul,mul_comm]
  obtain ⟨N,hN⟩ := Nat.exists_eq_succ_of_ne_zero
    (show U.length ≠ 0 by rw [h₂]; positivity)
  let φ : Fin (N+1) ≃ Fin (n+1) × Fin m := Fintype.equivOfCardEq (by simp; exact hN.symm.trans h₂)
  have hh : vector (List.ofFn (names U hN)) = (m:ℝ) • vector (List.ofFn D) := by
    rw [list_names,hv]
  obtain ⟨R,⟨o,ho⟩,hr,ht⟩ := select φ hp hx hP hg hd (by linarith only [h₁,hl])
    (by linarith only [hd,hl]) (deck_march hf hN) h₁ ha (deck_names hf hN) hh
  obtain ⟨σ,hσ,hj⟩ := turn hP hg (fun i ↦ step_diff hp hx (ha i) (hr i)) ht hl ho
  have hu : (R ∘ σ) 0 = t := hσ
  have hf' := path hj (D:=D ∘ σ) (fun i ↦ hr (σ i))
  rw [hu] at hf'
  exact ⟨_,by simp,hf',permute_word σ⟩

end Rank

end Hinge

end Prism
end PMix.Fixed
