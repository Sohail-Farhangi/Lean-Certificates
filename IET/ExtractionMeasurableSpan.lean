module

public import IET.ExtractionMeasurableGlue
public import IET.ExtractionMeasurableFrame

/-! # Finite-span sections in a scalar extension -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

structure Bounded (J : Regular X K) (u : X → E) : Prop where
  vec : J.Vec u
  span : ∃ S : Submodule K E, FiniteDimensional K S ∧ ∀ x, u x ∈ S

namespace Bounded

theorem const (J : Regular X K) (a : E) : J.Bounded (fun _ => a) :=
  ⟨J.constant _,Submodule.span K {a},inferInstance,fun _ => Submodule.subset_span (by simp)⟩

theorem add (hu : J.Bounded u) (hv : J.Bounded v) : J.Bounded (fun x => u x + v x) := by
  obtain ⟨U,hU,h⟩ := hu.span
  obtain ⟨V,hV,h'⟩ := hv.span
  exact ⟨hu.vec.add hv.vec,U ⊔ V,inferInstance,
    fun x => Submodule.add_mem_sup (h x) (h' x)⟩

theorem smul (hu : J.Bounded u) {r : X → K} (hr : J.reg r) :
    J.Bounded (fun x => r x • u x) := by
  obtain ⟨U,hU,h⟩ := hu.span
  exact ⟨hu.vec.smul hr,U,hU,fun x => U.smul_mem _ (h x)⟩

theorem map (hu : J.Bounded u) (f : E →ₗ[K] E) : J.Bounded (fun x => f (u x)) := by
  obtain ⟨U,hU,h⟩ := hu.span
  exact ⟨hu.vec.map f,U.map f,inferInstance,fun x => ⟨_,h x,rfl⟩⟩

theorem sum {ι : Type*} (s : Finset ι) (t : ι → X → E) (ht : ∀ i, J.Bounded (t i)) :
    J.Bounded (fun x => ∑ i ∈ s, t i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const J (0 : E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ht i).add ih

theorem restrict (hu : J.Bounded u) (U : Submodule K E) (h : ∀ x, u x ∈ U) :
    J.Vec (fun x => (⟨u x,h x⟩ : U)) := by
  intro p
  obtain ⟨q,hq⟩ := p.exists_extend
  rw [← hq]
  exact hu.vec q

theorem test (hu : J.Bounded u) : MeasurableSet {x | u x = 0} := by
  obtain ⟨S,hS,h⟩ := hu.span
  simpa only [Submodule.mk_eq_zero] using (hu.restrict S h).test

theorem mul (hu : J.Bounded u) (hv : J.Bounded v) : J.Bounded (fun x => u x * v x) := by
  obtain ⟨U,hU,h⟩ := hu.span
  let z (x) : U := ⟨u x,h x⟩
  have hz : J.Vec z := hu.restrict U h
  let e := finBasis K U
  have he (x) : ∑ i, e.coord i (z x) • ((e i : E) * v x) = u x * v x := by
    have h₁ := congrArg U.subtype (e.sum_repr (z x))
    simp only [map_sum,map_smul,Submodule.coe_subtype] at h₁
    simp only [Basis.coord_apply,← smul_mul_assoc,← Finset.sum_mul,h₁]
    rfl
  have hi (i) : J.Bounded (fun x => e.coord i (z x) • ((e i : E) * v x)) :=
    (hv.map (LinearMap.mul K E (e i))).smul (hz (e.coord i))
  simpa only [he] using sum Finset.univ _ hi

theorem prod {ι : Type*} (s : Finset ι) (t : ι → X → E) (ht : ∀ i, J.Bounded (t i)) :
    J.Bounded (fun x => ∏ i ∈ s, t i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const J (1 : E)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (ht i).mul ih

theorem ite (hu : J.Bounded u) (hv : J.Bounded v) {s : Set X} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] : J.Bounded (fun x => if x ∈ s then u x else v x) := by
  obtain ⟨U,hU,h⟩ := hu.span
  obtain ⟨V,hV,h'⟩ := hv.span
  refine ⟨hu.vec.ite hv.vec hs,U ⊔ V,inferInstance,fun x => ?_⟩
  split
  · exact Submodule.mem_sup_left (h x)
  · exact Submodule.mem_sup_right (h' x)

end Bounded

end IET.Extraction.Regular
end
