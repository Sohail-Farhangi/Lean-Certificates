module

public import IET.SplitEncoding

/-! # Regularity of the denominator tests and the lifted code -/

@[expose] public section
noncomputable section
namespace IET.Split.Object

open Module IET.Extraction IET.Extraction.Regular

variable {X K E A ι κ : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
  [AddCommGroup A] [Module K A] {J : Regular X K} {R : X → Object K E A ι κ}

structure Good (J : Regular X K) (R : X → Object K E A ι κ) : Prop where
  glues : J.Glues
  tag : ∀ i, (J.extension E).reg (fun x => (R x).Y i)
  dom : J.Good (fun x => (R x).D)
  level : J.Hom (fun x => (R x).ℓ)
  values : ∀ i a, (J.extension E).reg (fun x => (R x).obs i a)

namespace Good
variable (h : Good J R)
include h

theorem evaluate (s : Finset (List ι)) (a : s → K) :
    (J.extension E).reg (fun x => (R x).eval s a) := by
  have hr (l : List ι) : (J.extension E).reg (fun x => mon (R x).Y l) := by
    induction l with
    | nil => exact (J.extension E).const 1
    | cons i l ih => exact (J.extension E).mul (h.tag i) ih
  simp only [eval,monMap,Fintype.linearCombination_apply,Algebra.smul_def]
  exact (J.extension E).sum _ _ (fun i => (J.extension E).mul ((J.extension E).const _) (hr _))

theorem quotient (s : Finset (List ι)) {u : X → E} (hu : (J.extension E).reg u) :
    J.Good (fun x => (LinearMap.range ((R x).eval s)).comap
      ((LinearMap.mulRight K (u x)).comp ((R x).eval s))) := by
  let F (x : X) : ((s → K) × (s → K)) →ₗ[K] E :=
    ((LinearMap.mulRight K (u x)).comp (((R x).eval s).comp (LinearMap.fst K _ _))) -
      ((R x).eval s).comp (LinearMap.snd K _ _)
  have hf : J.Good (fun x => LinearMap.ker (F x)) :=
    extension_kernel h.glues (fun v =>
      (J.extension E).sub ((J.extension E).mul (h.evaluate s v.1) hu) (h.evaluate s v.2))
  have he (x) : (LinearMap.ker (F x)).map (LinearMap.fst K _ _) =
      (LinearMap.range ((R x).eval s)).comap
        ((LinearMap.mulRight K (u x)).comp ((R x).eval s)) := by
    ext a
    constructor
    · rintro ⟨⟨b,c⟩,hb,rfl⟩
      exact ⟨c,(sub_eq_zero.mp (LinearMap.mem_ker.mp hb)).symm⟩
    · rintro ⟨c,hc⟩
      exact ⟨(a,c),sub_eq_zero.mpr hc.symm,rfl⟩
  simpa only [he] using hf.map (J.fixed (LinearMap.fst K _ _))

variable [Fintype κ] [FiniteDimensional K A]

theorem denominators (s : Finset (List ι)) : J.Good (fun x => (R x).den s) := by
  obtain ⟨p,hp,hp'⟩ := h.dom
  let e := finBasis K A
  let U (j : Fin (finrank K A) × κ) (x : X) :=
    (LinearMap.range ((R x).eval s)).comap
      ((LinearMap.mulRight K ((R x).obs j.2 (p x (e j.1)))).comp ((R x).eval s))
  have hu (j : Fin (finrank K A) × κ) : J.Good (U j) :=
    h.quotient s (extension_apply (F := fun x => (R x).obs j.2)
      (h.values j.2) (hp (e j.1)))
  apply good_all _ U hu
  intro x d
  constructor
  · intro hd j
    exact hd _ ((hp' x).map_mem (e j.1)) j.2
  · intro hd a ha i
    rw [← (hp' x).map_id a ha,← e.sum_repr a]
    rw [map_sum,map_sum,Finset.mul_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul,map_smul,mul_smul_comm]
    exact Submodule.smul_mem _ _ (hd (j,i))

theorem graphs (s : Finset (List ι)) {d : X → s → K} (hd : J.Vec d) :
    J.Good (fun x => (R x).graph s (d x)) := by
  let T := A × (Code κ s → K)
  let a : T →ₗ[K] A := LinearMap.fst K _ _
  let b : T →ₗ[K] (Code κ s → K) := LinearMap.snd K _ _
  let L (x) := (LinearMap.proj none).comp b - (R x).ℓ.comp a
  let F (i : κ) (x : X) := ((R x).eval s).comp ((row s i).comp b) -
    (LinearMap.mulLeft K ((R x).eval s (d x))).comp (((R x).obs i).comp a)
  have hF (i : κ) : J.Good (fun x => LinearMap.ker (F i x)) :=
    extension_kernel h.glues (fun v =>
      (J.extension E).sub (h.evaluate s (row s i (b v)))
        ((J.extension E).mul (extension_apply (F := fun x => (R x).eval s)
          (h.evaluate s) hd) (h.values i (a v))))
  have hL : J.Hom L := (J.fixed _).sub (h.level.comp (J.fixed a))
  have hs := (h.dom.comap (J.fixed a)).inf hL.ker
  have hG := good_all (fun x => ⨅ i, LinearMap.ker (F i x))
    (fun i x => LinearMap.ker (F i x)) hF (fun _ _ => Submodule.mem_iInf _)
  have he (x) : (((R x).D.comap a ⊓ LinearMap.ker (L x)) ⊓
      ⨅ i, LinearMap.ker (F i x)) = (R x).graph s (d x) := by
    ext v
    rw [Submodule.mem_inf,Submodule.mem_inf,Submodule.mem_iInf]
    constructor
    · rintro ⟨⟨ha,hl⟩,hf⟩
      exact ⟨ha,sub_eq_zero.mp (LinearMap.mem_ker.mp hl),
        fun i => sub_eq_zero.mp (LinearMap.mem_ker.mp (hf i))⟩
    · rintro ⟨ha,hl,hf⟩
      exact ⟨⟨ha,sub_eq_zero.mpr hl⟩,fun i => sub_eq_zero.mpr (hf i)⟩
  simpa only [he] using hs.inf hG


variable [DecidableEq ι] [DecidableEq κ]

theorem codes (t : Trial ι κ) :
    MeasurableSet {x | (R x).Works t} ∧
    ∃ a : X → A, J.Vec a ∧ ∀ x, (a x,(R x).word t) ∈ (R x).graph t.1 ((R x).denom t) := by
  have hd : J.Vec (fun x => (R x).denom t) := selected_regular (h.denominators t.1) _
  have hg := h.graphs t.1 hd
  have hw : J.Good (fun x => (R x).words t.1 ((R x).denom t)) :=
    hg.map (J.fixed (LinearMap.snd K A (Code κ t.1 → K)))
  have ht : J.Vec (fun x => (R x).word t) := selected_regular hw _
  constructor
  · have hr := extension_apply (F := fun x => (R x).eval t.1) (h.evaluate t.1) hd
    exact ((J.extension E).test hr).compl.inter (J.test (ht (LinearMap.proj none))).compl
  obtain ⟨v,hv,hv'⟩ := good_lift hg (LinearMap.snd K _ _) ht (fun _ => selected_mem _ _)
  refine ⟨_,hv.map (LinearMap.fst K _ _),fun x => ?_⟩
  have he : (v x).2 = (R x).word t := (hv' x).2
  rw [← he]
  exact (hv' x).1

end Good
end IET.Split.Object
end
