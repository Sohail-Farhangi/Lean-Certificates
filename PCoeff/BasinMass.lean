module

public import PCoeff.BasinRect

/-! # A uniform product bound on the mass of visits to a rescaled box -/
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


def visits (p q : Rows (Fin k)) (E J : List (Arrow (Fin k))) (w : Fin k)
    (P : Module.End ℝ (Space k)) (X Y : Space k) :=
  ⋃ d : Port p E J q, d.event (slab q w P X Y)

theorem slab_vol (p : Rows (Fin k)) (w : Fin k) (hP : |LinearMap.det P| = 1)
    (hx : ∀ m, 0 ≤ X m) (hy : ∀ m, 0 ≤ Y m) :
    volume (region p (slab p w P X Y) (readWidth w)) ≤
      ENNReal.ofReal (∏ m, 4*(2*X m*Y m)) := by
  refine (measure_mono (slab_sub p w P hx hy)).trans ?_
  rw [← chest_pair (fun m ↦ mul_nonneg zero_le_two (hx m)) hy,Measure.volume_eq_prod,
    Measure.prod_prod,Measure.prod_prod]
  apply mul_le_mul_of_nonneg_left _ bot_le
  have h := measure_mono (μ:=volume) (Set.image_preimage_subset P (chest Y))
  rwa [Measure.addHaar_image_linearMap,hP,ENNReal.ofReal_one,one_mul] at h

theorem visit_bound (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hq : Reach p q) (w : Fin k) (hP : |LinearMap.det P| = 1)
    (hx : ∀ m, 0 ≤ X m) (hy : ∀ m, 0 ≤ Y m) :
    normalizer p E J * pairedLaw p E J (visits p q E J w P X Y) ≤
      ENNReal.ofReal (∏ m, 4*(2*X m*Y m)) := by
  refine le_trans ?_ (slab_vol q w hP hx hy)
  rw [kac C hs hc hq (slab_event ..) (read_gauge ..)]
  exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
