module

public import PCoeff.DuskNecessary
public import PCoeff.TrailSum

/-! # Interior suspension forbids equal proper endpoint functionals -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

theorem away (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hi : After p.top i m) (hj : After p.bottom j n) :
    ∃ y, diff p .top i j y ≠ 0 := by
  by_contra! h
  have hv (y) (hy : y ∈ cone p) : tip p.top y i = 0 := by
    have h₁ := hy.1 m
    have h₂ := hy.2 n
    have he : tip p.bottom y j - tip p.top y i = 0 := h y
    rw [Suspend.up,hi] at h₁
    rw [dn,hj] at h₂
    unfold tip at he ⊢
    linarith
  obtain ⟨U,V,he,_⟩ := List.eq_append_cons_of_mem (hp.2.2 i).1
  have hn := hp.1
  rw [he] at hn hv
  have hl : (U++[i]).Nodup := by
    have h' : (U++[i]++V).Nodup := by simpa using hn
    exact (List.nodup_append.mp h').1
  apply no_flat_sum ho (S:=(U++[i]).toFinset) ⟨i,by simp⟩
  intro y hy
  have hh := hv y hy
  rw [tip,suffix_position hn] at hh
  rw [List.sum_toFinset _ hl]
  change spanLen (U++[i]) y = _
  rw [spanLen_append]
  simpa [spanLen] using hh

theorem late_ne (hi : Late A x S i) (hm : m ∈ S) : i ≠ m :=
  fun h ↦ hi.1 (h.symm ▸ hm)

def Uncrowded (p : Rows (Fin k)) (x : Fin k → ℝ) (b : ℝ) :=
  ∀ i j, (∃ y, diff p .top i j y ≠ 0) → k*b < |diff p .top i j x|

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
