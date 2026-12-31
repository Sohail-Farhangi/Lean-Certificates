module

public import PCoeff.CavityBounded
public import PCoeff.RayWindow
public import PCoeff.FogEnd

/-! # A compacted visit at any accessible split -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Cavity
variable {E J : List (Arrow (Fin k))}


def dust (p q : Rows (Fin k)) (E J : List (Arrow (Fin k))) (i : Fin k) (β : Bool) (u : ℝ) :=
  ⋃ D : Port p E J q, D.event (reorient β ⁻¹' compacted (face β q) i u)

theorem dust_bound (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hq : Reach p q) (ha : 0 < a) (i : Fin k) (β : Bool) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Ioc (0:ℝ) 1,
      normalizer p E J * pairedLaw p E J (dust p q E J i β (a*u)) ≤
        ENNReal.ofReal (K*u^(k-1)) := by
  obtain ⟨l,h⟩ := hq
  obtain ⟨v,hv⟩ := hs.interior_point
  have ho : (interior (cone (face β q))).Nonempty := ⟨_,face_inside β (undo_inside h hs.1 hv)⟩
  obtain ⟨K,hK,hb⟩ := small_bound (face_valid β (h.valid hs.1)) ho i ha
  refine ⟨K,hK,?_⟩
  intro u hu
  refine le_trans ?_ (hb u hu)
  rw [← rotated_region β q i (compacted_event ..),
    kac C hs hc ⟨l,h⟩ (event_oriented β (compacted_event ..)) (read_gauge ..)]
  exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
