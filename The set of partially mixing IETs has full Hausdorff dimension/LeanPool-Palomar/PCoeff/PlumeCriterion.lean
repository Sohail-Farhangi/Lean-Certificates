module

public import PCoeff.PlumeProfileBound
public import PCoeff.PlumeSums
public import PCoeff.PlumeAsymptotic

/-! # A direct profile criterion for the summable envelope -/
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

theorem Profile.trimmed (ha : 0 < a) (ht : 0 < t)
    (h : P.Profile p (a*t) (P.expand a t x) (P.lift t z))
    (hr : P.expand a t x P.main ∈ Ioc a (2*a)) : P.Trim p t x z := by
  obtain ⟨hw,hj⟩ := h.pin ha hr
  obtain ⟨hb,hs⟩ := h.sums ha ht hr.1
  exact ⟨hw,hj,hb,fun _ hm ↦ h.ordered ha ht hm,hs,
    fun _ hm hn ↦ h.scaled_each ha ht hm hn,fun _ hm ↦ h.scaled_flags ha ht hm⟩

theorem of_profiles (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hK : 1 ≤ K) (hm : ∀ u, MeasurableSet (F u))
    (hs : ∀ u, 0 < u → ∀ y ∈ F u, P.Profile p (K*u) y.1 y.2) : P.Envelope p K F := by
  have hk := zero_lt_one.trans_le hK
  refine ⟨hp,ho,hk,hm,?_,?_⟩
  · intro u hu y hy
    have hh := (hs u hu y hy).main
    have he : u < 2*K*u := lt_mul_of_one_lt_left hu (by linarith only [hK])
    rw [← mul_assoc (2:ℝ)] at hh
    exact ⟨⟨he.trans hh.1,hh.2.1⟩,hh.1⟩
  intro a u ha hu y hy
  have he : P.chart a (K*u/a) y ∈ diced P.main F a u := hy
  exact Profile.trimmed (P:=P) (x:=y.1) (z:=y.2) ha (div_pos (mul_pos hk hu) ha)
    (by rw [mul_div_cancel₀ _ ha.ne'];exact hs u hu _ he.1) he.2

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
