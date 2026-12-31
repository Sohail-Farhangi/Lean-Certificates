module

public import PCoeff.RankFree
public import PCoeff.EdgeSingle
public import PCoeff.EdgeShear

/-! # The removed tail contributes no more than its translate -/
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

variable {e : Arrow (Fin k)}


theorem reflect_share (h : Step p e r) (hp : p.Valid) (hw : WidthStep e x Y)
    (hr : ∀ a ∈ off e x Y, a ∈ G → a + stepShift p e x ∈ G) :
    share G (off e x Y) ≤ share G (moved r e Y) := by
  let F := (fun t ↦ t + stepShift p e x) ⁻¹' G
  have hc := h.cuts hp hw
  have he : share F (off e x Y) = share G (moved r e Y) := by
    have ht : F ∩ off e x Y =
        (fun t ↦ t + stepShift p e x) ⁻¹' (G ∩ moved r e Y) := by
      ext t
      rw [Set.mem_inter_iff,Set.mem_preimage,Set.mem_preimage,Set.mem_inter_iff,← moved_iff hc hw h.1]
    rw [share,ht,measureReal_def,measure_preimage_add_right]
    rfl
  rw [← he]
  exact measureReal_mono (fun _ ha ↦ ⟨hr _ ha.2 ha.1,ha.2⟩)
    (measure_ne_top_of_subset Set.inter_subset_right (by simp [off]))

theorem score_step (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Faithful p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 ≤ d) (hl : 2*d < X w) (hz : e.matrix ℝ *ᵥ z ∈ cone p) :
    value p x (e.matrix ℝ *ᵥ z) (product ℝ (e::l) *ᵥ Pi.single w 1) (-d) ≤
      value r Y z (product ℝ l *ᵥ Pi.single w 1) (-d) := by
  have hh := reflect_share he hp hs (fun a ha hg ↦ reflected he h hp hf hs hw hj hd hl ha hg)
  apply sub_nonpos.mp
  rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hh ⊢
  rw [single_change he hp hs _ _ _ hz]
  exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr hh)

end Rank

end Hinge

end Prism
end PMix.Fixed
