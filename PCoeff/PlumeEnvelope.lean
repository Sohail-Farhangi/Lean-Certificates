module

public import PCoeff.PlumePrice
public import PCoeff.MeshLast

/-! # From the normalized bounds to admissible bands -/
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

structure Envelope (P : Plan k) (p : Rows (Fin k)) (K : ℝ) (F : ℝ → Set (Joint k)) : Prop where
  valid : p.Valid
  openSet : (interior (cone p)).Nonempty
  positive : 0 < K
  meas : ∀ u, MeasurableSet (F u)
  wide : ∀ u, 0 < u → ∀ y ∈ F u, y.1 P.main ∈ Ioc u 1 ∧ 2*K*u < y.1 P.main
  trim : ∀ a u, 0 < a → 0 < u → P.pull F K a u ⊆ fitsChart P p (K*u/a)

theorem Envelope.measurable (h : P.Envelope p K F) (a u : ℝ) :
    MeasurableSet (P.pull F K a u) :=
  ((h.meas u).inter (measurableSet_Ioc.preimage
    ((measurable_pi_apply P.main).comp measurable_fst))).preimage
    (P.chart _ _).continuous_of_finiteDimensional.measurable

theorem Envelope.applies (h : P.Envelope p K F) (ha : 0 < a) (hu : 0 < u) :
    ∃ t ∈ Ioc (0:ℝ) 1, P.pull F K a u ⊆ fitsChart P p t := by
  by_cases he : (P.pull F K a u).Nonempty
  · obtain ⟨y,hy⟩ := he
    have hh : P.chart a (K*u/a) y ∈ diced P.main F a u := hy
    have hx := (h.wide u hu _ hh.1).2
    refine ⟨_,⟨div_pos (mul_pos h.positive hu) ha,?_⟩,h.trim a u ha hu⟩
    rw [div_le_iff₀ ha,one_mul]
    linarith only [hx,hh.2.2]
  exact ⟨1,⟨one_pos,le_rfl⟩,(not_nonempty_iff_eq_empty.mp he).subset.trans (empty_subset _)⟩

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
