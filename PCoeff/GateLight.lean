module

public import PCoeff.GateRegular
public import PCoeff.CutGeneric

/-! # Scale-invariant limits on the total suspension and relative gap -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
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

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}


theorem light_event (q : Rows (Fin k)) (w : Fin k) (C : List (Fin k)) (δ : ℝ) :
    Dock.Event {y : Joint k | Light q w C δ y.1 y.2} := by
  constructor
  · have hx (m) : Measurable (fun y : Joint k ↦ y.1 m) :=
      (measurable_pi_apply m).comp measurable_fst
    have hz (m) : Measurable (fun y : Joint k ↦ y.2 m) :=
      (measurable_pi_apply m).comp measurable_snd
    have hr : Measurable (fun y : Joint k ↦ height q y.2) := (row q).continuous_of_finiteDimensional.measurable.comp measurable_snd
    have ht : Measurable (fun y : Joint k ↦ total q y.2) :=
      (total q).continuous_of_finiteDimensional.measurable.comp measurable_snd
    have hs : Measurable (fun y : Joint k ↦ spanLen C y.1) := by
      simp_rw [Defect.Riding.span_vector]
      exact (RankBand.line _).continuous_of_finiteDimensional.measurable.comp measurable_fst
    simp only [Light,ofPred_and,ofPred_forall]
    exact (measurableSet_lt measurable_const (Finset.measurable_fun_sum _ (fun m _ ↦ hz m))).inter
      ((measurableSet_le hs (measurable_const.mul (hx w))).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (ht.mul (hx i))
            (measurable_const.mul (((measurable_pi_apply w).comp hr).mul (hx w)))))
  intro x z s t hs ht
  have hg : spanLen C (s • x) = s * spanLen C x := by
    rw [Defect.Riding.span_vector,Defect.Riding.span_vector,smul_dotProduct,smul_eq_mul]
  have hw (i) (v : ℝ) : t*v * (s * x i) = s*t*(v * x i) := by ring
  simp only [Light,mem_ofPred_eq,hg,show height q (t • z) = t • height q z from
    map_smul (row q) _ _,map_smul,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
    mul_pos_iff_of_pos_left ht,mul_left_comm δ s,mul_le_mul_iff_right₀ hs,hw,
    mul_left_comm δ (s*t),mul_le_mul_iff_right₀ (mul_pos hs ht)]

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
