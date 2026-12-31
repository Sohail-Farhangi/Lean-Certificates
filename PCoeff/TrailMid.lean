module

public import PCoeff.FilOnly
public import PCoeff.HingeNarrow

/-! # The height controls both flags and the signed coordinate at residual letters -/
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


theorem fan_mid (L : Fan p i j w) (hz : z ∈ cone p)
    (hi : m ≠ i) (hw : m ≠ w) : |z m| ≤ height p z m := by
  obtain ⟨B,hb⟩ := L.bottom
  have h : Terminal p.bottom i := ⟨B++[w],by simpa using hb⟩
  obtain ⟨a,ha⟩ := Terminal.next L.top L.valid.1 (fun o ↦ (L.valid.2.2 o).1) hw
  obtain ⟨b,hb⟩ := h.next L.valid.2.1 (fun o ↦ (L.valid.2.2 o).2) hi
  have hu := hz.1 a
  have hv := hz.2 b
  rw [Suspend.up,ha] at hu
  rw [dn,hb] at hv
  have hm := up_le hz m
  have hn := dn_le hz m
  rw [Suspend.up] at hm
  rw [dn] at hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem fan_still (L : Fan p i j w) (hi : m ≠ i) (hj : m ≠ j) (hw : m ≠ w)
    (z : Fin k → ℝ) : position p.top (select i w z) m = 0 ∧
    position p.bottom (select i w z) m = 0 := by
  obtain ⟨A,ha⟩ := L.tail
  obtain ⟨B,hb⟩ := L.bottom
  have ht := L.valid.1
  have hu := L.valid.2.1
  have hf := L.valid.2.2 m
  rw [ha] at ht
  rw [hb] at hu
  rw [ha,hb] at hf ⊢
  simp [hi,hj,hw] at hf
  exact ⟨select_left ht (by simp) (by simp) hf.1 z,select_left hu (by simp) (by simp) hf.2 z⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
