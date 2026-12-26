module

public import IET.ExtractionMeasurablePivot

/-! # Rational subspaces, their rank tests and the measurable image calculus -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module

variable {X K A B C : Type*} [MeasurableSpace X] [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

namespace Regular

variable {J : Regular X K} {u v : X → K} {a b : X → A}
  {f g : X → A →ₗ[K] B} {l : X → B →ₗ[K] C}

variable {U V : X → Submodule K A} {W : X → Submodule K B}

/-- A subspace family is regular if it admits a regular projection. -/
def Good (J : Regular X K) (U : X → Submodule K A) : Prop :=
  ∃ p : X → A →ₗ[K] A, J.Hom p ∧ ∀ x, LinearMap.IsProj (U x) (p x)

theorem bot (J : Regular X K) : J.Good (fun _ => (⊥ : Submodule K A)) :=
  ⟨_, J.fixed 0, fun _ => LinearMap.IsProj.bot K A⟩

theorem top (J : Regular X K) : J.Good (fun _ => (⊤ : Submodule K A)) :=
  ⟨_, J.fixed LinearMap.id, fun _ => LinearMap.IsProj.top K A⟩

variable [FiniteDimensional K A] [FiniteDimensional K B]

theorem Vec.test (ha : J.Vec a) : MeasurableSet {x | a x = 0} := by
  let e := finBasis K A
  have he : {x | a x = 0} = ⋂ i, {x | e.coord i (a x) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    refine ⟨fun h i => by rw [h,map_zero], fun h => ?_⟩
    rw [← e.sum_repr (a x)]
    exact Finset.sum_eq_zero fun i _ => by rw [← Basis.coord_apply,h i,zero_smul]
  rw [he]
  exact MeasurableSet.iInter (fun i => J.test (ha (e.coord i)))

theorem Vec.eq (ha : J.Vec a) (hb : J.Vec b) : MeasurableSet {x | a x = b x} := by
  simpa only [sub_eq_zero] using (ha.sub hb).test

theorem Good.mem (hU : J.Good U) (ha : J.Vec a) : MeasurableSet {x | a x ∈ U x} := by
  obtain ⟨p,hp,h⟩ := hU
  simp only [(h _).mem_iff_map_id]
  exact (hp.apply ha).eq ha

theorem Good.le (hU : J.Good U) (hV : J.Good V) : MeasurableSet {x | U x ≤ V x} := by
  obtain ⟨p,hp,h⟩ := hU
  obtain ⟨q,hq,h'⟩ := hV
  have he : {x | U x ≤ V x} = {x | (q x).comp (p x) = p x} := by
    ext x
    exact ⟨fun hh => LinearMap.ext (fun w => (h' x).map_id _ (hh ((h x).map_mem w))),
      fun hh v hv => (h' x).mem_iff_map_id.mpr (by
        have heq : q x (p x v) = p x v := LinearMap.congr_fun hh v
        rwa [(h x).map_id _ hv] at heq)⟩
  rw [he]
  exact (hq.comp hp).vec.eq hp.vec

theorem Good.rank [CharZero K] (hU : J.Good U) :
    Measurable (fun x => finrank K (U x)) := by
  obtain ⟨p,hp,h⟩ := hU
  apply measurable_to_countable'
  intro n
  have he : {x | finrank K (U x) = n} = {x | LinearMap.trace K A (p x) = (n : K)} := by
    ext x
    simp only [Set.mem_ofPred_eq,(h x).trace,Nat.cast_inj]
  change MeasurableSet {x | finrank K (U x) = n}
  rw [he]
  exact J.eq (hp.vec (LinearMap.trace K A)) (J.const (n : K))

theorem Hom.range (hf : J.Hom f) : J.Good (fun x => LinearMap.range (f x)) := by
  obtain ⟨g,hg,h⟩ := hf.solve
  refine ⟨_, hf.comp hg, fun x => ⟨fun w => ⟨g x w,rfl⟩, ?_⟩⟩
  rintro _ ⟨a,rfl⟩
  exact h x a

theorem Hom.ker (hf : J.Hom f) : J.Good (fun x => LinearMap.ker (f x)) := by
  obtain ⟨g,hg,h⟩ := hf.solve
  refine ⟨_, (J.fixed LinearMap.id).sub (hg.comp hf), fun x => ⟨?_,?_⟩⟩
  · intro v
    change f x (v - g x (f x v)) = 0
    rw [map_sub,h,sub_self]
  · intro v hv
    change v - g x (f x v) = v
    rw [LinearMap.mem_ker.mp hv,map_zero,sub_zero]

theorem Good.map (hU : J.Good U) (hf : J.Hom f) : J.Good (fun x => (U x).map (f x)) := by
  obtain ⟨p,hp,h⟩ := hU
  simpa only [LinearMap.range_comp,(h _).range] using (hf.comp hp).range

theorem Good.comap (hW : J.Good W) (hf : J.Hom f) :
    J.Good (fun x => (W x).comap (f x)) := by
  obtain ⟨p,hp,h⟩ := hW
  have he : (fun x => (W x).comap (f x)) =
      (fun x => LinearMap.ker (f x - (p x).comp (f x))) := by
    funext x
    ext a
    simp only [Submodule.mem_comap, (h x).mem_iff_map_id, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    exact eq_comm
  rw [he]
  exact (hf.sub (hp.comp hf)).ker

theorem Good.inf (hU : J.Good U) (hV : J.Good V) : J.Good (fun x => U x ⊓ V x) := by
  obtain ⟨p,hp,h⟩ := hU
  have he : (fun x => U x ⊓ V x) = (fun x => ((V x).comap (p x)).map (p x)) := by
    funext x
    ext v
    refine ⟨fun hv => ⟨v, ?_, (h x).map_id _ hv.1⟩, ?_⟩
    · change p x v ∈ V x
      rw [(h x).map_id _ hv.1]
      exact hv.2
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(h x).map_mem _,hw⟩
  rw [he]
  exact (hV.comap hp).map hp

end Regular
end IET.Extraction
end
