module

public import PCoeff.MosaicUnit
public import PCoeff.TourExtreme

/-! # The shear of the long tour -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)


def stretch (p : Rows (Fin k)) (w : Fin k) (n : ℕ) (x : Space k) :=
  x + (n * period p w x) • atom w

theorem stretch_eq (h : Axis p o w U V) (hq : growsAt p w (V++[o]) n q)
    (x : Space k) : product ℝ q *ᵥ x = stretch p w n x := by
  have ht : spanLen (V++[o]) x = period p w x := by
    have he := (rail_of h).last_eq x
    rw [← spanLen_full h.1.2.1 (fun i ↦ (h.1.2.2 i).2),h.2.2.2] at he
    rw [show spanLen (w::(V++[o])) x = x w + spanLen (V++[o]) x by simp [spanLen]] at he
    unfold period
    linarith only [he]
  rw [hq.2,stretch,ht]

theorem long_atom (h : Rail p w) : period p w (atom w) = 0 := by
  obtain ⟨U,hu⟩ := h.top
  have hn := h.ok.1
  have hm := (h.ok.2.2 w).1
  rw [hu] at hn hm
  rw [period,hu,zero_after hn w hm]

theorem other (hi : i ≠ w) (p : Rows (Fin k)) (n : ℕ) (x : Space k) :
    stretch p w n x i = x i := by simp [stretch,atom,hi]

theorem at_w (p : Rows (Fin k)) (w : Fin k) (n : ℕ) (x : Space k) :
    stretch p w n x w = x w + n * period p w x := by simp [stretch,atom]

theorem period_stretch (h : Rail p w) (n : ℕ) (x : Space k) :
    period p w (stretch p w n x) = period p w x := by
  have h₁ := h.last_eq (stretch p w n x)
  have h₂ := h.last_eq x
  rw [at_w] at h₁
  simp only [stretch,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,show ∑ i, atom w i = 1 by simp [atom],mul_one] at h₁
  unfold stretch
  unfold period at *
  linarith only [h₁,h₂]

end Mosaic

end PMix.Fixed
