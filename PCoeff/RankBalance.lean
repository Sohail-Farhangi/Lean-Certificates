module

public import PCoeff.RankClear
public import PCoeff.EdgeLast

/-! # A flux identity for two terminal pieces -/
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


def bit (G : Set ℝ) (a : ℝ) : ℝ := if a ∈ G then 1 else 0

theorem bit_letter (hx : ∀ i, 0 < x i) (ha : a ∈ piece A x i)
    (hi : i ∈ A) (hj : j ∈ A) :
    vector [i] j = bit (piece A x j) a := by
  have h : a ∈ piece A x j ↔ j = i := ⟨fun h ↦ piece_unique hx h ha hj hi, by rintro rfl; exact ha⟩
  simp [vector_one,Pi.single_apply,bit,h,eq_comm]

theorem balance (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : follows p x U a b)
    (hne : U ≠ [])
    (ht : ∀ m : ℕ, 0 < m → m < U.length →
      ((p.iet x)^[m] a ∈ piece p.top x i ↔ (p.iet x)^[m] a ∈ piece p.bottom x j)) :
    vector U i - vector U j = bit (piece p.top x i) a - bit (piece p.bottom x j) b := by
  induction U generalizing a with
  | nil => contradiction
  | cons w U ih =>
    rw [follows] at hf
    have h₁ := bit_letter hx hf.1 (hp.2.2 w).1 (hp.2.2 i).1
    have h₂ := bit_letter hx (arrives hp hx hf.1) (hp.2.2 w).2 (hp.2.2 j).2
    by_cases hu : U = []
    · subst U
      have he : p.iet x a = b := hf.2
      rw [h₁,h₂,he]
    have hh := ih hf.2 hu (by
      intro m hm hm'
      simpa only [Function.iterate_succ_apply] using ht (m+1) (by omega) (by simpa using hm'))
    have hpos := List.length_pos_iff.mpr hu
    have he : p.iet x a ∈ piece p.top x i ↔ p.iet x a ∈ piece p.bottom x j :=
      ht 1 (by decide) (by simp [hpos])
    have hb : bit (piece p.top x i) (p.iet x a) = bit (piece p.bottom x j) (p.iet x a) := by
      simp only [bit,he]
    rw [cons_vector,Pi.add_apply,Pi.add_apply,h₁,h₂]
    linarith only [hb,hh]

end Rank

end Hinge

end Prism
end PMix.Fixed
