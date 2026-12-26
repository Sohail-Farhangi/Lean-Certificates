module

public import IET.LocalLawKernel

/-! # A single isomorphism class of marked lattices

Since the pair (exact kernel, time kernel) ranges over a countable
set and is transported by every arrow, almost every pair is equivalent
to one chosen pair. The transport to this common model is a countable
measurable choice. This gives both fixed ranks at once.
-/

@[expose] public section
noncomputable section
namespace IET.Clock

open IET.Boundary Filter MeasureTheory Set Mixing

variable {G X : Type*} [AddCommGroup G]

theorem countable_automorphisms [Countable G] [Module.Finite ℤ G] :
    Countable (G ≃+ G) := by
  let _ : Countable (AddSubgroup (G × G)) := countable_subgroups
  let graph (D : G ≃+ G) : AddSubgroup (G × G) :=
    { carrier := {p | D p.1 = p.2}
      zero_mem' := map_zero D
      add_mem' := fun {x y} hx hy => (map_add D x.1 y.1).trans (congrArg₂ (· + ·) hx hy)
      neg_mem' := fun {x} hx => (map_neg D x.1).trans (congrArg Neg.neg hx) }
  have hinj : Function.Injective graph := by
    intro D E h
    ext a
    have hx : (a, D a) ∈ graph E := by rw [← h]; rfl
    exact Eq.symm hx
  exact hinj.countable

abbrev Shape (G : Type*) [AddCommGroup G] := AddSubgroup G × AddSubgroup G

def Align (B A : Shape G) (D : G ≃+ G) : Prop :=
  ∀ v, (v ∈ B.1 ↔ D v ∈ A.1) ∧ (v ∈ B.2 ↔ D v ∈ A.2)

theorem Align.refl (A : Shape G) : Align A A (AddEquiv.refl _) :=
  fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem Align.trans {A B C : Shape G} {D E : G ≃+ G}
    (h : Align B A D) (h' : Align C B E) : Align C A (E.trans D) :=
  fun v => ⟨(h' v).1.trans (h (E v)).1, (h' v).2.trans (h (E v)).2⟩

theorem Align.symm {A B : Shape G} {D : G ≃+ G} (h : Align B A D) :
    Align A B D.symm := by
  intro v
  simpa using And.intro (h (D.symm v)).1.symm (h (D.symm v)).2.symm

variable [Countable G] [Module.Finite ℤ G] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {R : X → X}

theorem align_ae (hR : Ergodic R μ) (a : X → Shape G)
    (hm : ∀ B, MeasurableSet {x | a x = B})
    (ha : ∀ x, ∃ D, Align (a (R x)) (a x) D) :
    ∃ (x₀ : X) (D : X → G ≃+ G), (∀ E, MeasurableSet {x | D x = E}) ∧
      ∀ᵐ x ∂μ, Align (a x) (a x₀) (D x) := by
  classical
  let _ : Countable (AddSubgroup G) := countable_subgroups
  let orbit (A : Shape G) : Set X := {x | ∃ D, Align (a x) A D}
  have hf (h : Shape G → Prop) : MeasurableSet {x | h (a x)} := by
    have he : {x | h (a x)} = ⋃ B : {b | h b}, {x | a x = B.val} := by
      ext x
      constructor
      · exact fun hx => mem_iUnion.mpr ⟨⟨a x,hx⟩,rfl⟩
      intro hx
      obtain ⟨B,hB⟩ := mem_iUnion.mp hx
      change a x = B.val at hB
      change h (a x)
      rw [hB]
      exact B.property
    rw [he]
    exact MeasurableSet.iUnion (fun _ => hm _)
  have hinv (A : Shape G) : R ⁻¹' orbit A = orbit A := by
    ext x
    obtain ⟨D,hD⟩ := ha x
    exact ⟨fun ⟨E,hE⟩ => ⟨_,hE.trans hD.symm⟩,fun ⟨E,hE⟩ => ⟨_,hE.trans hD⟩⟩
  have hfull : ∃ x₀, ∀ᵐ x ∂μ, x ∈ orbit (a x₀) := by
    by_contra h
    rw [not_exists] at h
    have h0 (A : range a) : ∀ᵐ x ∂μ, x ∉ orbit A.val := by
      obtain ⟨x₀,hx⟩ := A.property
      rw [← hx]
      exact (hR.ae_mem_or_ae_notMem
        (hf (fun B => ∃ D, Align B (a x₀) D)).nullMeasurableSet
        (.of_forall fun x => congrArg (fun U : Set X => x ∈ U) (hinv (a x₀)))).resolve_left (h x₀)
    obtain ⟨x,hx⟩ := (ae_all_iff.mpr h0).exists
    exact hx ⟨_,mem_range_self x⟩ ⟨_,Align.refl _⟩
  obtain ⟨x₀,hx⟩ := hfull
  let choose (A : Shape G) := if h : ∃ D, Align A (a x₀) D then h.choose else AddEquiv.refl _
  refine ⟨x₀, fun x => choose (a x),fun E => hf (fun B => choose B = E),?_⟩
  filter_upwards [hx] with x h
  unfold choose
  change ∃ D, Align (a x) (a x₀) D at h
  rw [dite_eq_left h]
  exact h.choose_spec

theorem align_law_ae (hR : Ergodic R μ) (r : X → G →+ ℝ) (ν : X → Measure (Phase G))
    (hr : ∀ v, Measurable (fun x => r x v)) (hm : Measurable ν)
    (D : X → G ≃+ G) (hp : ∀ x, MeasurePreserving (pull (D x).toAddMonoidHom) (ν x) (ν (R x)))
    (ht : ∀ x v, r (R x) v = 0 ↔ r x (D x v) = 0) :
    ∃ (x₀ : X) (B : X → G ≃+ G), (∀ E, MeasurableSet {x | B x = E}) ∧
      ∀ᵐ x ∂μ, Align (annihilator (ν x), (r x).ker)
        (annihilator (ν x₀), (r x₀).ker) (B x) := by
  apply align_ae hR (fun x => (annihilator (ν x), (r x).ker))
  · rintro ⟨K,N⟩
    simp only [Prod.mk.injEq]
    exact Measurable.setOf ((measurable_subgroup_test _ (measurable_annihilator hm) K).and
      (measurable_subgroup_test (fun x => (r x).ker) (fun a => (hr a).eq_const 0) N))
  exact fun x => ⟨D x, fun v => ⟨pull_annihilator (hp x) v, ht x v⟩⟩

end IET.Clock
end
