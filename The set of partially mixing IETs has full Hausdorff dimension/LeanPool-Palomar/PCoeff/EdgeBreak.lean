module

public import PCoeff.EdgeOverlap

/-! # A forbidden simultaneous hit on the two strips at a cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


structure Break (p : Rows (Fin k)) (x : Fin k → ℝ) (i j : Fin k) : Prop where
  eq : position p.top x i + x i = position p.top x j
  ne : p.jump x i ≠ p.jump x j
  bal : Balanced p i j

theorem forbidden (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : Break p x i j)
    (hs : |s| ≤ x i) (ht : t ∈ Set.Ico (position p.top x j) (position p.top x j + |s|))
    (ht' : t ∈ piece p.top x j) (ha : t ∈ good p x v s) :
    t + p.jump x j ∉ good p x v s := by
  intro hb
  obtain ⟨hf,hg⟩ := good_pair ha hb
  have hi : t - |s| ∈ piece p.top x i :=
    ⟨by linarith only [ht.1,h.eq,hs],by linarith only [ht.2,h.eq]⟩
  rcases le_total 0 s with h₀|h₀
  · rw [abs_of_nonneg h₀] at hi
    simp only [first,last,max_eq_left h₀,max_eq_right (neg_nonpos.mpr h₀),sub_zero] at hf hg
    exact h.ne (Iff.mpr (overlap hp hx hi ht' hf hg h.bal) rfl).symm
  rw [abs_of_nonpos h₀] at hi
  simp only [first,last,max_eq_right h₀,max_eq_left (neg_nonneg.mpr h₀),sub_zero] at hf hg
  obtain ⟨z,hz,he⟩ := h.bal
  exact h.ne (Iff.mp (overlap hp hx ht' hi hf hg ⟨z,hz,he.symm⟩) rfl).symm

end Edge

end PMix.Fixed
