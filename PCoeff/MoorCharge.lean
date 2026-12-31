module

public import PCoeff.MoorInitial
public import PCoeff.MoorAxes
public import PCoeff.MoorCouple

/-! # Charging a nonempty cell at the saved scale ratio -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

variable {N : ℕ} {L : Tags k N}

namespace Screen
variable {B₀ : Screen k}


theorem final_cost (hij : i ≠ j) (hR : 0 < R) (hu : 0 < u)
    (hg : a * (1/b) ≤ (1/2:ℝ)^N) :
    start k (8*R) u * u * a * (1/b) ≤ (1/2:ℝ)^N * ((8*(8*R)^2)^k * u^(k-1)) := by
  have hk := count hij i
  rw [Finset.card_singleton] at hk
  rw [show k-1 = k-2+1 by omega,pow_succ u]
  unfold start
  linarith only [mul_le_mul_of_nonneg_right hg
    (show 0 ≤ (8*(8*R)^2)^k * u^(k-2) * u by positivity)]

theorem charge (B₀ : Screen k) (hR : 0 < R) (hu : 0 < u)
    (hn : o ∈ A) (hv : (B₀.cell q A R u L).Nonempty) :
    Paid q B₀.i (B₀.cell q A R u L) (widths B₀.i B₀.j (8*R) u (gauge L))
      (depth (8*R) (gauge L)) ((1/2:ℝ)^N * ((8*(8*R)^2)^k * u^(k-1))) := by
  obtain ⟨⟨x,z⟩,v,hg,hv⟩ := hv
  obtain ⟨n,m,hl,he⟩ := hg.gain hv.left
  have ht := (B₀.initial q A hR u L).couple (start_nn _ _ hu.le) (by positivity) hu
    (gauge_pos L n) hl B₀.ne (hg.one hv.left) (hg.one hv.right)
    ⟨B₀.first n,B₀.core₁ n,B₀.skip₁ n,by
      rintro y z' ⟨v',hg',hv'⟩
      exact inflate hR hv'.area hg' (hv'.axis₁ n)⟩
    ⟨B₀.last n,B₀.core₂ n,B₀.skip₂ n,by
      rintro y z' ⟨v',hg',hv'⟩
      exact inflate hR hv'.area hg' (hv'.axis₂ n)⟩
    (B₀.aggregate q A hR u L) (B₀.beam q A hR hu L) hn m
  obtain ⟨S,hS⟩ := ht
  exact hS.paid (final_cost B₀.ne hR hu he)

end Screen

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
