module

public import PCoeff.BasinSizes
public import PCoeff.BasinMass

/-! # Any finite family with a total of k−1 thin coordinates is negligible -/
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


structure Frame (p : Rows (Fin k)) where
  chart : Rows (Fin k)
  reach : Reach p chart
  w : Fin k
  P : Module.End ℝ (Space k)
  unit : |LinearMap.det P| = 1
  horizontal : Finset (Fin k)
  vertical : Finset (Fin k)
  count : horizontal.card + vertical.card = k-1

def Frame.region (H : Frame p) (E J : List (Arrow (Fin k))) (R u : ℝ) :=
  visits p H.chart E J H.w H.P (size H.horizontal R u) (size H.vertical R u)

theorem Frame.bound (H : Frame p) (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hr : 0 ≤ R) (hu : 0 ≤ u) :
    normalizer p E J * pairedLaw p E J (H.region E J R u) ≤
      ENNReal.ofReal ((8*R^2)^k*u^(k-1)) := by
  have hh := visit_bound C hs hc H.reach H.w H.unit
    (size_nn H.horizontal hr hu) (size_nn H.vertical hr hu)
  rwa [sizes,H.count] at hh

variable {α : Type}

def family (L : α → Frame p) (E J : List (Arrow (Fin k))) (R u : ℝ) :=
  ⋃ a, (L a).region E J R u

theorem negligible [Finite α] (L : α → Frame p) (C : Cut p E J) (hs : Standard p)
    (hc : Clean (E++J)) (hr : 0 ≤ R) :
    Tendsto (fun u ↦ (pairedLaw p E J).real (family L E J R u) / scale k u)
      (𝓝[>] 0) (𝓝 0) := by
  let _ := Fintype.ofFinite α
  have hh : 0 ≤ (8*R^2)^k := by positivity
  apply decay _ _ (norm_good C hs) (Finset.sum_nonneg (s:=Finset.univ) (fun _ : α ↦ fun _ ↦ hh))
  intro u hu
  refine (mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le).trans ?_
  rw [tsum_fintype,Finset.mul_sum,Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hh (pow_nonneg hu.1.le _))]
  exact Finset.sum_le_sum fun a _ ↦ (L a).bound C hs hc hr hu.1.le

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
