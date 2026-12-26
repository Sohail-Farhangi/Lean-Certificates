module

public import IET.VertexPeriod
public import IET.EndpointKernel

/-!
# Redundant vertex coordinates on the kernel
If a character is nontrivial, the zero-cochain condition uniquely fixes the
additive ambiguity in the endpoint labels. Thus the kernel embeds linearly into
the vector space of all top endpoints. Its elementary moves are row-monomial.
-/

@[expose] public section

noncomputable section

namespace IET.Vertex

open IET.Endpoint

variable {ι F : Type*} [Field F] [Fintype ι] {u v : List ι} {q : ι → Fˣ}
    (hu : OrderList u) (hv : OrderList v)

def Homogeneous (u v : List ι) (q : ι → Fˣ) (d : Data ι F) : Prop :=
  Fits q d ∧ (∃ c e, Paths u v d c e) ∧ cochain q d = 0

omit [Fintype ι] in
include hu hv in
theorem homogeneous_unique (hq : ∃ i, q i ≠ 1) {d d' : Data ι F}
    (h : Homogeneous u v q d) (h' : Homogeneous u v q d') (he : cycle d' = cycle d) :
    d' = d := by
  obtain ⟨hd,⟨c,e,hp⟩,hz⟩ := h
  obtain ⟨hd',⟨c',e',hp'⟩,hz'⟩ := h'
  have hh := (unique_up_to_constant hu hv hd hd' hp hp' he).2
  obtain ⟨i,hi⟩ := hq
  have hne : (q i : F) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hi (Units.ext h))
  have hn := congrFun hz' i
  rw [hh, cochain_shift, hz, Pi.zero_apply, zero_sub, neg_eq_zero] at hn
  have ht : c' - c = 0 := (mul_eq_zero.mp hn).resolve_left hne
  simpa [ht, shift] using hh

def vertices (y : (period hu hv q).ker) : Data ι F :=
  ((kernel_iff hu hv y.val).mp y.property).choose

theorem vertices_spec (y : (period hu hv q).ker) :
    Homogeneous u v q (vertices hu hv y) ∧ cycle (vertices hu hv y) = y.val.val := by
  obtain ⟨c,e,hd,hp,hc,hz⟩ := ((kernel_iff hu hv y.val).mp y.property).choose_spec
  exact ⟨⟨hd,⟨c,e,hp⟩,hz⟩,hc⟩

theorem vertices_combination (hq : ∃ i, q i ≠ 1) (y z : (period hu hv q).ker) (a b : F) :
    vertices hu hv (a • y + b • z) =
      combine (vertices hu hv y) (vertices hu hv z) (fun x t ↦ a*x + b*t) := by
  obtain ⟨⟨hd,⟨c,e,hp⟩,hz⟩,hc⟩ := vertices_spec hu hv y
  obtain ⟨⟨hd',⟨c',e',hp'⟩,hz'⟩,hc'⟩ := vertices_spec hu hv z
  obtain ⟨h,hc''⟩ := vertices_spec hu hv (a • y + b • z)
  symm
  apply homogeneous_unique hu hv hq h
  · refine ⟨?_, ⟨_,_,hp.combine_data hp' _⟩, ?_⟩
    · intro i
      simp only [combine]
      have he := hd i
      have he' := hd' i
      linear_combination a*he + b*he'
    · funext i
      have he := congrFun hz i
      have he' := congrFun hz' i
      simp only [cochain, combine, Pi.zero_apply] at he he' ⊢
      linear_combination a*he + b*he'
  · rw [hc'']
    change _ = a • y.val.val + b • z.val.val
    rw [← hc, ← hc']
    funext i
    simp only [cycle, combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The embedding into both top endpoints of every interval. -/
def coordinates (hq : ∃ i, q i ≠ 1) : (period hu hv q).ker →ₗ[F] ((ι × Bool) → F) where
  toFun y := topValue (vertices hu hv y)
  map_add' y z := by
    have hh := vertices_combination hu hv hq y z 1 1
    rw [one_smul, one_smul] at hh
    rw [hh]
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> simp [topValue, combine]
  map_smul' a y := by
    have hh := vertices_combination hu hv hq y y a 0
    rw [zero_smul, add_zero] at hh
    rw [hh]
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> simp [topValue, combine]

theorem coordinates_injective (hq : ∃ i, q i ≠ 1) :
    Function.Injective (coordinates hu hv hq) := by
  intro y z h
  apply Subtype.ext
  apply Subtype.ext
  rw [← (vertices_spec hu hv y).2, ← (vertices_spec hu hv z).2]
  funext i
  exact congrArg₂ (· - ·) (congrFun h (i,true)) (congrFun h (i,false))

/-- Transfer a row-monomial formula on homogeneous data to the kernel's actual
coordinate embedding. This formulation also works for compositions. -/
theorem coordinate_rows {u' v' : List ι} {q' : ι → Fˣ}
    (hu' : OrderList u') (hv' : OrderList v') (hq : ∃ i, q i ≠ 1) (hq' : ∃ i, q' i ≠ 1)
    (S : Subgroup Fˣ) (T : Data ι F → Data ι F)
    (hr : Rows S (Homogeneous u v q) T)
    (ht : ∀ d, Homogeneous u v q d → Homogeneous u' v' q' (T d))
    (A : (period hu hv q).ker → (period hu' hv' q').ker)
    (ha : ∀ y, cycle (T (vertices hu hv y)) = (A y).val.val) :
    ∀ i, ∃ j, ∃ c ∈ S, ∀ y,
      coordinates hu' hv' hq' (A y) i = (c : F) * coordinates hu hv hq y j := by
  intro i
  obtain ⟨j,c,hc,h⟩ := hr i
  refine ⟨j,c,hc,?_⟩
  intro y
  have hd := (vertices_spec hu hv y).1
  have he := homogeneous_unique hu' hv' hq' (ht _ hd) (vertices_spec hu' hv' (A y)).1
    ((vertices_spec hu' hv' (A y)).2.trans (ha y).symm)
  change topValue (vertices hu' hv' (A y)) i = _
  rw [he]
  exact h _ hd

end IET.Vertex

end
