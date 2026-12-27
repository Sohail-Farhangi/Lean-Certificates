module
public import Revision.YDScale
public import Revision.YDPalette
public import Revision.YDCore
public import Revision.YQShear

/-! Base configurations and the cocycle constraint at their chosen translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
open Reduction
open scoped ENNReal
variable {K : Type} [Group K] [MeasurableSpace K] {Z Y : Process}
    (a : Raw Z K) {B : Set Z.Y} {F : Set R} {V : Set K}

def conf (Z : Process) (A : Set Z.Y) (F : Set R) (t : ℤ) :=
  {z | z ∈ A ∧ ∀ p ∈ F, Z.R (p.eval t) z ∈ A}

def good (B : Set Z.Y) (F : Set R) (V : Set K) (t : ℤ) :=
  {z | z ∈ B ∧ ∀ p ∈ F, Z.R (p.eval t) z ∈ B ∧ a.c (p.eval t) z ∈ V}

theorem good_meas (hb : MeasurableSet B) (hf : F.Finite) (hv : MeasurableSet V) (t : ℤ) :
    MeasurableSet (good a B F V t) := by
  simp only [good,Set.ofPred_and,Set.ofPred_forall]
  exact hb.inter (MeasurableSet.biInter hf.countable fun p _ =>
    ((Z.mp _).measurable hb).inter ((a.meas _ ) hv))

theorem conf_meas (hb : MeasurableSet B) (hf : F.Finite) (t : ℤ) :
    MeasurableSet (conf Z B F t) := by
  simp only [conf,Set.ofPred_and,Set.ofPred_forall]
  exact hb.inter (MeasurableSet.biInter hf.countable fun p _ => (Z.mp _).measurable hb)

theorem color_forces {ι : Type} (c : K → ι) (hc : ∀ x y, c x = c y → x * y⁻¹ ∈ V)
    (h0 : ∀ p ∈ F, p.eval 0 = 0)
    {D : Set R} {z : Z.Y} {n : ℤ} {k : ℕ} {x : R}
    (hz : z ∈ conf Z B D n) (hx : x ∈ D)
    (h : ∀ p ∈ F, x + scale p k ∈ D ∧
      c (a.c ((x+scale p k).eval n) z) = c (a.c (x.eval n) z)) :
    Z.R (x.eval n) z ∈ good a B F V (k*n) := by
  refine ⟨hz.2 x hx,fun p hp => ?_⟩
  obtain ⟨hd,he⟩ := h p hp
  have hs : (x+scale p k).eval n = p.eval (k*n) + x.eval n := by
    rw [eval_add,scale_eval,h0 p hp,sub_zero,add_comm]
  have hm := hz.2 _ hd
  rw [hs,Z.add] at hm
  have ht := hc _ _ he
  rw [hs,a.add,mul_inv_cancel_right] at ht
  exact ⟨hm,ht⟩

end Katznelson.Lifting.Averaging.FinitePattern
end
