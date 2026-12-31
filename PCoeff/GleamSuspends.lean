module

public import PCoeff.GleamFlash
public import PCoeff.MeshLead

/-! # The supplementary restrictions hold eventually on the limiting profile -/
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


theorem generic_pair (i w : Fin k) :
    ∀ᵐ y : Joint k ∂volume, y.2 i ≠ 0 ∧ y.2 i + y.2 w ≠ 0 := by
  let P : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ z i + z w
      map_add' := fun a b ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun a b ↦ by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add] }
  have hh : ∀ᵐ z : Fin k → ℝ ∂volume, z i + z w ≠ 0 :=
    avoid P 1 (by change (1:ℝ)+1 ≠ 0; norm_num) 0
  refine avoid_pair (fun _ z ↦ z i ≠ 0 ∧ z i + z w ≠ 0) ?_ ?_
  · have hm (m : Fin k) : Measurable (fun y : Joint k ↦ y.2 m) :=
      (measurable_pi_apply m).comp measurable_snd
    exact (measurableSet_eq_fun (hm i) measurable_const).compl.inter
      (measurableSet_eq_fun ((hm i).add (hm w)) measurable_const).compl
  exact ((generic_z i).and hh).mono fun _ h ↦ Eventually.of_forall fun _ ↦ h

theorem Corner.suspends (h : Corner F₀ b₀ u₀) (L : Fan p i j w) (ho : opening p i w z)
    (hi : z i ≠ 0) (hs : z i + z w ≠ 0) :
    ∀ᶠ t in F₀, 0 < ∑ m, pinch i w (u₀ t / b₀ t) z m ∧
      collar k * total p (pinch i w (u₀ t / b₀ t) z) < z i := by
  have hl := (closing i w z).comp h.rel
  have hv : Continuous (fun v : Fin k → ℝ ↦ ∑ m, v m) :=
    continuous_finsetSum _ fun _ _ ↦ continuous_apply _
  have hp : 0 < ∑ m, select i w z m := ho.2.1.lt_of_ne (by rw [sum_select L.ne]; exact hs.symm)
  have ht := ((total p).continuous_of_finiteDimensional.tendsto _).comp hl
  exact (((hv.tendsto _).comp hl).eventually (lt_mem_nhds hp)).and
    ((ht.const_mul (collar k)).eventually (gt_mem_nhds (ho.secure L hi)))

end Strand

end Hinge

end Prism
end PMix.Fixed
