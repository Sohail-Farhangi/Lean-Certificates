module

public import PCoeff.TrailReduced
public import PCoeff.TrailReach

/-! # Single-sector estimate for arbitrary primitive orders -/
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

variable {f : Fin k → ℕ} {N₀ : ℕ}


theorem sector_general (hr : 0 ≤ R) (p : Rows (Fin k)) (f : Fin k → ℕ) :
    volume (sector p R f) ≤ ENNReal.ofReal ((8*R)^k) := by
  have hh : sector p R f ⊆ chest (longSide f) ×ˢ chest (shortSide R f) :=
    fun _ h ↦ ⟨h.1,h.2.1⟩
  refine (measure_mono hh).trans_eq ?_
  rw [chest_pair (fun i ↦ by unfold longSide; positivity)
    (fun i ↦ by unfold shortSide; positivity)]
  have he (m) : 4*(longSide f m*shortSide R f m) = 8*R := by
    unfold longSide shortSide
    field_simp
    ring
  simp_rw [he]
  simp

theorem sector_gain (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hr : 0 ≤ R) (h : k*N₀ < f i) (hb : f j = 0) :
    volume (sector p R f) ≤ ENNReal.ofReal ((8*R)^k*(1/2:ℝ)^N₀) := by
  obtain ⟨m,b,hm,hb',hh⟩ := reach_gap hp ho h hb
  rcases hh with he|he
  · exact reduced_volume hr hb' he (channels p.top p.bottom R f) (fun _ h ↦ h.1) (fun _ h ↦ (h.2 m hm).1)
  exact reduced_volume hr hb' he (channels p.top p.bottom R f) (fun _ h ↦ h.1) (fun _ h ↦ (h.2 m hm).2)

end Strand

end Hinge

end Prism
end PMix.Fixed
