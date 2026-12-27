module
public import Revision.EHJoint

/-! Strong subadditivity of Shannon entropy, by an inequality on each conditioning atom. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X A B C : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {f : X → A} {g : X → B} {h : X → C}

theorem entropy_submod (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    observableEntropy μ (fun x => (f x,g x,h x)) + observableEntropy μ f ≤
      observableEntropy μ (fun x => (f x,g x)) + observableEntropy μ (fun x => (f x,h x)) := by
  let w (a : A) (z : B × C) := μ.real ((fun x => (f x,g x,h x)) ⁻¹' {(a,z)})
  have h₀ (a : A) : (∑ z, w a z) = μ.real (f ⁻¹' {a}) := by
    have ht := sum_measureReal_observable_fibres μ (hg.prodMk hh)
      (hf (measurableSet_singleton a))
    refine Eq.trans (sum_congr rfl fun z _ => ?_) ht
    unfold w
    congr 1
    ext x
    simp
  have hb (a : A) (b : B) : (∑ c, w a (b,c)) = μ.real ((fun x => (f x,g x)) ⁻¹' {(a,b)}) := by
    have ht := sum_measureReal_observable_fibres μ hh
      ((hf.prodMk hg) (measurableSet_singleton (a,b)))
    refine Eq.trans (sum_congr rfl fun c _ => ?_) ht
    unfold w
    congr 1
    ext x
    simp [and_assoc]
  have hc (a : A) (c : C) : (∑ b, w a (b,c)) = μ.real ((fun x => (f x,h x)) ⁻¹' {(a,c)}) := by
    have ht := sum_measureReal_observable_fibres μ hg
      ((hf.prodMk hh) (measurableSet_singleton (a,c)))
    refine Eq.trans (sum_congr rfl fun b _ => ?_) ht
    unfold w
    congr 1
    ext x
    simp [and_comm,and_left_comm]
  have hl := sum_le_sum (s:=univ) fun a _ =>
    unnormalized_joint (w a) (fun _ => measureReal_nonneg) _ (h₀ a)
  simp only [hb,hc,shannonEntropy,sum_add_distrib,sum_sub_distrib,sum_neg_distrib] at hl
  unfold observableEntropy shannonEntropy
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=A) (α₂:=B),
    Fintype.sum_prod_type (α₁:=A) (α₂:=C)]
  simpa only [w,sub_eq_add_neg] using hl

end Katznelson.TailBound
end
