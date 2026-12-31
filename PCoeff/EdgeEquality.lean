module

public import PCoeff.EdgeSwitch
public import PCoeff.EdgeMeas

/-! # One-step conservation of the full endpoint score -/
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


variable {s : ℝ}

theorem equal_share (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (v : Fin k → ℝ) (hs : |s| ≤ y e.winner) :
    share (good p x v s) (off e x y) = share (good p x v s) (moved q e y) := by
  have hc := h.cuts hp hw
  have he : good p x v s ∩ off e x y =
      (fun t ↦ t + stepShift p e x) ⁻¹' (good p x v s ∩ moved q e y) := by
    ext t
    rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_inter_iff,← moved_iff hc hw h.1]
    exact and_congr_left fun ht ↦ switched hp hc hw ht hs
  rw [share,he,measureReal_def,measure_preimage_add_right]
  rfl

theorem weight_congr (hp : p.Valid) (hx : ∀ i, 0 < x i)
    {E F : Set ℝ} (h : ∀ t ∈ base x, t ∈ E ↔ t ∈ F) :
    weight p x z E = weight p x z F := by
  have ht (A : List (Fin k)) (ha : A.Nodup) (hf : ∀ j, j ∈ A) (u : Fin k → ℝ) :
      tally E A x u = tally F A x u := by
    apply Finset.sum_congr rfl
    intro i _
    have he : E ∩ piece A x i = F ∩ piece A x i := by
      ext t
      exact and_congr_left fun hi ↦ h t (piece_subset_base ha hf hx i hi)
    rw [share,share,he]
  exact congrArg₂ (· + ·) (ht _ hp.1 (fun j ↦ (hp.2.2 j).1) _)
    (ht _ hp.2.1 (fun j ↦ (hp.2.2 j).2) _)

end Edge

end PMix.Fixed
