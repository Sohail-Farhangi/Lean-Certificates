module

public import PCoeff.InkOpposite
public import PCoeff.InkHigh

/-! # No legal two-letter word represents a letter in a solitary class -/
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

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


theorem avoid (hs : Solitary r) (hr : Standard r) (h : Reach r p) (hx : ∀ o, 0 < x o)
    (hi : i ≠ w) (hj : j ≠ w) (he : height p (delta [i,j] w) = 0)
    (ht : position p.top (delta [i,j] w) w = 1)
    (hf : follows p x [i,j] a b) : False := by
  have hp := h.valid hr.1
  have h₀ := arrives hp hx hf.1
  have h₁ : p.iet x a ∈ piece p.top x j := hf.2.1
  have hb := (sides he w).symm.trans ht
  have hs₀ : ∑ o, delta [i,j] w o = 1 := by rw [charge]; norm_num

  have ho := split hp.1 (fun o ↦ (hp.2.2 o).1) ht hi hj
  have hl := split hp.2.1 (fun o ↦ (hp.2.2 o).2) hb hi hj
  have hne : i ≠ j := by
    intro e
    subst j
    rcases ho with ⟨A,B,hu,hA,hB⟩|⟨A,B,hu,hA,hB⟩ <;>
      have hn := hp.1 <;> rw [hu] at hn <;> exact hn.disjoint hA (List.mem_cons_of_mem _ hB)
  have hdi : delta [i,j] w i = 1 := by simp [triple,hne,hi]
  have hdj : delta [i,j] w j = 1 := by simp [triple,hne.symm,hj]
  rcases ho with h'|h'
  · obtain ⟨_,ht'⟩ := edges hp.1 h'
    rcases hl with g|g
    · have hu := separate hp he hs₀ hx (edges hp.2.1 g).1 ht' (Or.inr ⟨rfl,rfl⟩) hdj hne
      exact h₀.2.not_ge (hu.trans h₁.1)
    · have hu := (edges hp.2.1 g).2
      rw [flipDelta] at he ht'
      exact opposite hs hr h hne.symm hj hi he ht' hu
  obtain ⟨ht₁,ht₂⟩ := edges hp.1 h'
  rw [flipDelta] at ht₁ ht₂
  rcases hl with g|g
  · exact opposite hs hr h hne hi hj he ht₂ (edges hp.2.1 g).2
  · have hu := (edges hp.2.1 g).2
    rw [flipDelta] at hu
    have hf' := separate hp he hs₀ hx ht₁ hu (Or.inl ⟨rfl,rfl⟩) hdi hne.symm
    exact h₁.2.not_ge (hf'.trans h₀.1)

end Ink

end Hinge

end Prism
end PMix.Fixed
