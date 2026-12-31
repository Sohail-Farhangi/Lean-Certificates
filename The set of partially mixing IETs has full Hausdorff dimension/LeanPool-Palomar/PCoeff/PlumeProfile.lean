module

public import PCoeff.PlumePrice

/-! # Concrete sufficient bounds before normalization -/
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

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}
namespace Plan
variable {F : ℝ → Set (Joint k)} {K : ℝ} {W : Set (Joint k)}

structure Profile (P : Plan k) (p : Rows (Fin k)) (b : ℝ) (x z : Fin k → ℝ) : Prop where
  pos : ∀ m, 0 < x m
  room : z ∈ cone p
  win : x P.win ∈ Ioc (1:ℝ) 2 ∧ |z P.win| ≤ 4
  main : 2*b < x P.main ∧ x P.main ≤ 1 ∧ |z P.main| ≤ 4
  rare : ∀ m ∈ P.rare, x P.pivot ≤ x m ∧ x m ≤ 4*b
  signed : x P.main * |gather P.rare z| ≤ b
  aux : x P.main * |gather P.rest z| ≤ b
  each : ∀ m ∈ P.outer, height p z m * x m ≤ b ∧ |z m| * x m ≤ b

theorem Profile.pin (ha : 0 < a)
    (h : P.Profile p (a*t) (P.expand a t x) (P.lift t z))
    (hr : P.expand a t x P.main ∈ Ioc a (2*a)) :
    (|x P.win| ≤ 4 ∧ |z P.win| ≤ 4) ∧ (|x P.main| ≤ 4 ∧ |z P.main| ≤ 4) := by
  obtain ⟨hw,hz⟩ := h.win
  have hj := h.main.2.2
  rw [P.lift_win] at hz
  rw [P.lift_main] at hj
  rw [P.expand_at,horizontal,ite_eq_left rfl,mem_Ioc] at hw
  rw [P.expand_at,horizontal,ite_eq_right P.ne,ite_eq_right P.away,mem_Ioc] at hr
  refine ⟨⟨abs_le.mpr ⟨by linarith,by linarith⟩,hz⟩,abs_le.mpr ?_,hj⟩
  exact ⟨le_of_mul_le_mul_left (by linarith only [hr.1,ha]) ha,
    le_of_mul_le_mul_left (by linarith only [hr.2,ha]) ha⟩

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
