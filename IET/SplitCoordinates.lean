module

public import IET.ExtractionMeasurableCanonicalGood
public import IET.ExtractionMeasurableDependences

/-! # Regular coordinate calculus for the generic frame field -/

@[expose] public section
noncomputable section
namespace IET.Split

open Module IET.Extraction IET.Extraction.Regular

variable {X K E A B ι : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    {J : Regular X K}

theorem good_all [Fintype ι] (S : X → Submodule K A)
    (W : ι → X → Submodule K A) (h : ∀ i, J.Good (W i))
    (he : ∀ x a, a ∈ S x ↔ ∀ i, a ∈ W i x) : J.Good S := by
  classical
  have aux (s : Finset ι) : ∃ V : X → Submodule K A, J.Good V ∧
      ∀ x a, a ∈ V x ↔ ∀ i ∈ s, a ∈ W i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,J.top,fun x a => by simp⟩
    | @insert i s _ ih =>
      obtain ⟨V,hV,hv⟩ := ih
      exact ⟨_,(h i).inf hV,fun x a => by simp [Submodule.mem_inf,hv]⟩
  obtain ⟨V,hV,hv⟩ := aux Finset.univ
  have h' : S = V := by funext x; ext a; simp [he,hv]
  rwa [h']

theorem extension_apply {F : X → A →ₗ[K] E}
    (hf : ∀ a, (J.extension E).reg (fun x => F x a)) {a : X → A} (ha : J.Vec a) :
    (J.extension E).reg (fun x => F x (a x)) := by
  let e := finBasis K A
  have h := (J.extension E).sum Finset.univ
    (fun i x => algebraMap K E (e.coord i (a x)) * F x (e i))
    (fun i => (J.extension E).mul (embed E (ha (e.coord i))) (hf (e i)))
  convert h using 1
  funext x
  simpa only [map_sum,map_smul,Basis.coord_apply,Algebra.smul_def] using
    (congrArg (F x) (e.sum_repr (a x))).symm

theorem extension_kernel (hJ : J.Glues) {F : X → A →ₗ[K] E}
    (hf : ∀ a, (J.extension E).reg (fun x => F x a)) :
    J.Good (fun x => LinearMap.ker (F x)) := by
  let e := finBasis K A
  let f x i := F x (e i)
  let r := e.equivFun.toLinearMap
  have he (x) : (LinearMap.ker (Fintype.linearCombination K (f x))).comap r =
      LinearMap.ker (F x) := by
    ext a
    rw [Submodule.mem_comap,LinearMap.mem_ker,LinearMap.mem_ker]
    have h : Fintype.linearCombination K (f x) (r a) = F x a := by
      rw [Fintype.linearCombination_apply]
      simpa only [map_sum,map_smul] using! congrArg (F x) (e.sum_repr a)
    rw [h]
  simpa only [he] using (hJ.dependences (f := f) (fun i => hf (e i))).comap (J.fixed r)

theorem good_lift {U : X → Submodule K A} (hU : J.Good U) (f : A →ₗ[K] B)
    {b : X → B} (hb : J.Vec b) (hm : ∀ x, b x ∈ (U x).map f) :
    ∃ a : X → A, J.Vec a ∧ ∀ x, a x ∈ U x ∧ f (a x) = b x := by
  obtain ⟨p,hp,hp'⟩ := hU
  obtain ⟨q,hq,hq'⟩ := ((J.fixed f).comp hp).solve
  refine ⟨_,hp.apply (hq.apply hb),fun x => ⟨(hp' x).map_mem _,?_⟩⟩
  obtain ⟨a,ha,he⟩ := hm x
  have he' : f (p x a) = b x := by rw [(hp' x).map_id _ ha,he]
  exact (show f (p x (q x (b x))) = b x by rw [← he']; exact hq' x a)

variable [Fintype ι] [DecidableEq ι]

def selected (U : Submodule K (ι → K)) (i : ι) :=
  Pi.single i 1 - canonical U (Pi.single i 1)

theorem selected_mem (U : Submodule K (ι → K)) (i : ι) : selected U i ∈ U :=
  by simpa only [selected,neg_sub] using U.neg_mem (canonical_sub U (Pi.single i 1))

theorem selected_regular {U : X → Submodule K (ι → K)} (h : J.Good U) (i : ι) :
    J.Vec (fun x => selected (U x) i) := (J.constant _).sub (h.canonical (Pi.single i 1))

theorem selected_natural (σ : K ≃+* K) (U V : Submodule K (ι → K))
    (h : ∀ v, σ ∘ v ∈ V ↔ v ∈ U) (i : ι) :
    selected V i = σ ∘ selected U i := by
  have he : σ ∘ (Pi.single i 1 : ι → K) = Pi.single i 1 := by
    ext j
    by_cases hij : j = i
    · simp [hij]
    · simp [hij]
  have hc := canonical_natural σ h (Pi.single i 1)
  rw [he] at hc
  unfold selected
  rw [hc]
  ext j
  exact (congrArg (fun y => y - σ (canonical U (Pi.single i 1) j)) (congrFun he j).symm).trans
    (map_sub σ _ _).symm

omit [FiniteDimensional K B] in
theorem selected_detect {U : Submodule K (ι → K)} (f : (ι → K) →ₗ[K] B)
    {v : ι → K} (hv : v ∈ U) (hn : f v ≠ 0) : ∃ i, f (selected U i) ≠ 0 := by
  by_contra! h
  let T : (ι → K) →ₗ[K] B := f.comp (LinearMap.id - canonical U)
  have ht : T = 0 := by
    apply (Pi.basisFun K ι).ext
    intro i
    rw [Pi.basisFun_apply]
    exact h i
  apply hn
  have he := DFunLike.congr_fun ht v
  simpa only [T,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,canonical_zero hv,
    sub_zero,LinearMap.zero_apply] using he

end IET.Split
end
