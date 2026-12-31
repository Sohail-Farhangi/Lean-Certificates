module

public import PCoeff.AxisDisjoint
public import PCoeff.AxisSection

/-! # A family inside one normalized profile has a finite leading coefficient -/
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


namespace Axis
open Real
variable {η K : ℝ} {m n : ℕ} {a₁ t₁ : ℝ → ℝ}

variable {l r : ℕ × ℕ} {f g : ℝ → ℝ} {U V : ℝ → Prop}

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℝ} {H₁ H₂ : Ω → ℝ}
    {B₁ B₂ : Ω → Prop} {γ : ℝ → Ω}
variable {J J₁ J₂ G₁ : Ω → Set ℝ}
open Defect.Riding PMix.Zip
variable {Z₁ X₁ : Ω → Fin k → ℝ}

open Plume
variable {P : Plan k}

variable {F : ℝ → Set (Joint k)}


def cap (P : Plan k) (p : Rows (Fin k)) (K u : ℝ) :=
  {y : Joint k | P.Profile p (K*u) y.1 y.2}

theorem cap_tests (Q P : Plan k) (p : Rows (Fin k)) (K : ℝ) : Tests Q K (cap P p K) :=
  fun _ sl y ↦ chart_profile (path_x Q _ _ y) (path_z Q _ _ y) sl p P
    ((scalar ..).mul (path_first sl Q y))

theorem slice (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hK : 1 ≤ K) (h : Tests P K F) (hs : ∀ u, 0 < u → F u ⊆ cap P p K u) : Limit F := by
  have he : P.Envelope p K F := Plan.of_profiles hp ho hK
    (h.meas (zero_lt_one.trans_le hK)) (fun u hu _ hy ↦ hs u hu hy)
  refine ⟨?_,_,asymptotic h he⟩
  intro u hu
  have ha : F u ⊆ ⋃ m ∈ Finset.range (steps u + 1), diced P.main F (point u m) u := by
    intro y hy
    have hv := (he.wide u hu.1 y hy).1
    obtain ⟨m,hn,hm⟩ := point_first hu hv.1 hv.2
    exact mem_iUnion₂.mpr ⟨m,hn,hy,hm⟩
  apply ne_top_of_le_ne_top _ ((measure_mono ha).trans (measure_biUnion_finset_le _ _))
  exact ENNReal.sum_ne_top.mpr fun m _ ↦ he.finite (mul_pos hu.1 (by positivity)) hu.1

end Axis

end Strand

end Hinge

end Prism
end PMix.Fixed
