module

public import PCoeff.PickEntry
public import PCoeff.BoxCount

/-! # Finite list for a uniform integral bilinear estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Band
variable {i j : Fin k} {t : ℝ}

open Pressure.Gauge
variable {H : Matrix (Fin k) (Fin k) ℝ}

variable {X : Type} (W : ℝ → Window (Gaps r A J) X) {b B t' : ℝ} {j₀ : ℕ}

variable {D u β R h : ℝ}


def realForm (r : Rows (Fin k)) (u : ℝ) (c : Block r A J 1)
    (F : Matrix (Fin k) (Fin k) ℤ) :=
  defect r u F * product ℝ (spell c)

def ExactForm (r : Rows (Fin k)) (u : ℝ) (c : Block r A J 1)
    (w v : Block r A J n) (R e : ℝ) :=
  ∃ F : Matrix (Fin k) (Fin k) ℤ, (∀ i j, |(F i j:ℝ)| ≤ R) ∧
    ∀ x ∈ tile v, ∀ y ∈ reverseTile w, |y ⬝ᵥ (realForm r u c F *ᵥ x)| ≤ u*R*e^2

include C hs in
theorem exact_list (hu : u ∈ Set.Ioc (0:ℝ) (1/2)) (hR : 1 ≤ R)
    (hB : 0 ≤ B) (hb : k*B ≤ R) (c : Block r A J 1)
    (hi : ∀ x, ‖(product ℝ (spell c))⁻¹ *ᵥ x‖ ≤ B * ‖x‖)
    (E : Set (Block r A J (n+1+n)))
    (he : ∀ w v : Block r A J n, w ∈ fibre E c v → ExactForm r u c w v R t) :
    Listable (m:=n) (n:=n) E c (R*t) ((5*R)^(k*k)) := by
  classical
  obtain ⟨f,hf⟩ := pick hs (C.loop c) hB hi hu.1 hu.2
  refine ⟨(box k R).image f,(Nat.cast_le.mpr Finset.card_image_le).trans
    (box_count k hR),fun w v hw ↦ ?_⟩
  obtain ⟨F,hF,h⟩ := he w v hw
  refine ⟨f F,Finset.mem_image_of_mem f (mem_box F hF),fun x hx y hy ↦ ?_⟩
  obtain ⟨heq,h₀⟩ := hf F
  change (f F).mat = realForm r u c F at heq
  have hr := h x hx y hy
  rw [← heq] at hr
  have hn := zero_le_one.trans hR
  have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg ((f F).mat (f F).row (f F).col))
  refine hr.trans ?_
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₀ hn) (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hn (sq_nonneg t))]

end Return

end PMix.Fixed
