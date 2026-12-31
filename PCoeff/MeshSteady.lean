module

public import PCoeff.MeshLimits

/-! # Stabilization of the vertical admissibility test -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


def steady (p : Rows (Fin k)) (y : Fin k → ℝ) :=
  y ∈ interior (cone p) ∧ 0 ≤ ∑ m, y m

def opening (p : Rows (Fin k)) (i w : Fin k) (z : Fin k → ℝ) :=
  select i w z ∈ cone p ∧ 0 ≤ ∑ m, select i w z m ∧ ∃ s, 0 < s ∧ steady p (pinch i w s z)

theorem closing (i w : Fin k) (z : Fin k → ℝ) :
    Tendsto (fun s ↦ pinch i w s z) (𝓝 (0:ℝ)) (𝓝 (select i w z)) := by
  have hh : Continuous (fun s ↦ pinch i w s z) := by
    simp_rw [pinch_eq]
    fun_prop
  simpa [pinch_eq] using hh.tendsto 0

theorem opening.agree (h : opening p i w z) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), steady p (pinch i w s z) := by
  obtain ⟨hc,h₀,a,ha,h₁,h₂⟩ := h
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)] with s hs ht
  have hp : 0 < s/a := div_pos hs ha
  have hn : 0 ≤ 1-s/a := sub_nonneg.mpr ((div_le_one ha).mpr (le_of_lt ht))
  have he : pinch i w s z = (s/a) • pinch i w a z + (1-s/a) • select i w z := by
    ext m
    rw [pinch_at,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      pinch_at,select]
    split
    · ring
    rw [mul_zero,add_zero,← mul_assoc,div_mul_cancel₀ _ ha.ne']
  rw [he]
  refine ⟨inside_plus (inside_smul h₁ hp) (cone_smul hc hn),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact add_nonneg (mul_nonneg hp.le h₂) (mul_nonneg hn h₀)

theorem steady_agrees (p : Rows (Fin k)) (i w : Fin k) (z : Fin k → ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), steady p (pinch i w s z) ↔ opening p i w z := by
  by_cases h : opening p i w z
  · exact h.agree.mono fun _ he ↦ iff_of_true he h
  have hf : ∀ᶠ s in 𝓝[>] (0:ℝ), ¬steady p (pinch i w s z) := by
    by_contra! hh
    have hl := (closing i w z).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    have hc : IsClosed {x : Fin k → ℝ | 0 ≤ ∑ m, x m} :=
      isClosed_le continuous_const (continuous_finsetSum _ (fun m _ ↦ continuous_apply m))
    exact h ⟨(cone_closed p).mem_of_frequently_of_tendsto
      (hh.mono fun _ he ↦ interior_subset he.1) hl,
      hc.mem_of_frequently_of_tendsto (hh.mono fun _ he ↦ he.2) hl,
      (hh.and_eventually self_mem_nhdsWithin).exists.imp fun s hs ↦ ⟨hs.2,hs.1⟩⟩
  exact hf.mono fun _ he ↦ iff_of_false he h

end Strand

end Hinge

end Prism
end PMix.Fixed
