module

public import PCoeff.MeshWall
public import PCoeff.MeshSteady
public import PCoeff.StrandMeas

/-! # Measurability of the fan events -/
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


theorem basin_meas (p : Rows (Fin k)) (i j w : Fin k) (a u : ℝ) :
    MeasurableSet (basin p i j w a u) := by
  have he : basin p i j w a u = {y : (Fin k → ℝ) × (Fin k → ℝ) |
      (∀ m, 0 < y.1 m) ∧ y.2 ∈ cone p ∧ height p y.2 ⬝ᵥ y.1 ≤ 1 ∧
      Cheap p w y.1 y.2 u ∧ y.1 w ∈ Ioc (1:ℝ) 2 ∧ y.1 j ≤ 4*u ∧
      y.1 i ∈ Ioc a (2*a)} := by
    ext y
    exact ⟨fun ⟨h,g,e,d,c,b,f⟩ ↦ ⟨h,g,e,d,c,b,f⟩,fun ⟨h,g,e,d,c,b,f⟩ ↦
      ⟨h,g,e,d,c,b,f⟩⟩
  have hm (m : Fin k) : Measurable (fun y : (Fin k → ℝ) × (Fin k → ℝ) ↦ y.1 m) :=
    (measurable_pi_apply m).comp measurable_fst
  rw [he]
  simp only [ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun m ↦ measurableSet_lt measurable_const (hm m)).inter
    (((cone_closed p).measurableSet.preimage measurable_snd).inter
      ((measurableSet_le (Sector.pairing_cont (H:=row p)).measurable measurable_const).inter
        ((cheap_meas p w u).inter ((measurableSet_Ioc.preimage (hm w)).inter
          ((measurableSet_le (hm j) measurable_const).inter
            (measurableSet_Ioc.preimage (hm i)))))))

end Strand

end Hinge

end Prism
end PMix.Fixed
