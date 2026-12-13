module
public import Szemeredi.WAPExtremes
public import Szemeredi.NullCover
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! # A compact minimal subsystem of a weakly compact orbit

For a countable group the uniform norm on a WAP orbit hull is separable.
Baire's theorem supplies a relatively open set small for this norm.
Minimality and the isometric translation action then yield a finite
uniform net made of translates of a single element.
-/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable.Ryll

variable {G : Type*} [Group G]

def shift (a : G) (x : G → ℝ) : G → ℝ := fun t => x (t*a)

theorem shift_cont (a : G) : Continuous (shift a) :=
  continuous_pi fun t => continuous_apply (t*a)

def Stable (K : Set (G → ℝ)) := ∀ a x, x ∈ K → shift a x ∈ K

def pieces (K : Set (G → ℝ)) : Set (Set (G → ℝ)) :=
  {H | H ⊆ K ∧ IsCompact H ∧ H.Nonempty ∧ Stable H}

variable {K H : Set (G → ℝ)}

theorem minimal (hk : IsCompact K) (hn : K.Nonempty) (hs : Stable K) :
    ∃ H, Minimal (· ∈ pieces K) H := by
  have ch : ∀ c ⊆ pieces K, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ Z ∈ pieces K, ∀ s ∈ c, Z ⊆ s := by
    intro c hc hd hn'
    have : Nonempty c := hn'.to_subtype
    have he : IsClosed (⋂₀ c) := isClosed_sInter fun _ h => (hc h).2.1.isClosed
    obtain ⟨P,hP⟩ := hn'
    have hu := (sInter_subset_of_mem hP).trans (hc hP).1
    refine ⟨⋂₀ c,⟨hu,hk.of_isClosed_subset he hu,?_,?_⟩,fun _ h => sInter_subset_of_mem h⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (show IsChain (· ⊇ ·) c from hd.symm).directedOn
        (fun _ h => (hc h).2.2.1) (fun _ h => (hc h).2.1)
        (fun _ h => (hc h).2.1.isClosed)
    · exact fun a x hx => mem_sInter.mpr fun _ h => (hc h).2.2.2 a x (mem_sInter.mp hx _ h)
  obtain ⟨H,_,hH⟩ := zorn_superset_nonempty (pieces K) ch K ⟨Subset.rfl,hk,hn,hs⟩
  exact ⟨H,hH⟩

/-- Any relatively open nonempty piece is hit within a common finite
set of right shifts of every element of a minimal subsystem. -/
theorem returns (hm : Minimal (· ∈ pieces K) H) {U : Set (G → ℝ)}
    (ho : IsOpen U) (hu : (H ∩ U).Nonempty) :
    ∃ D : Finset G, ∀ x ∈ H, ∃ a ∈ D, shift a x ∈ U := by
  obtain ⟨hK,hc,_,hs⟩ := hm.prop
  let E := ⋂ a : G, shift a ⁻¹' Uᶜ
  have he : IsClosed E := isClosed_iInter fun a => ho.isClosed_compl.preimage (shift_cont a)
  have hsE : Stable E := by
    intro a x hx
    refine mem_iInter.mpr fun b => ?_
    have hh : shift b (shift a x) = shift (b*a) x := by
      ext t
      simp [shift,mul_assoc]
    exact show shift b (shift a x) ∈ Uᶜ from hh.symm ▸
      (show shift (b*a) x ∈ Uᶜ from mem_iInter.mp hx (b*a))
  have cover : H ⊆ ⋃ a : G, shift a ⁻¹' U := by
    intro x hx
    by_contra hn
    have hxE : x ∈ E := mem_iInter.mpr fun a h => hn (mem_iUnion.mpr ⟨a,h⟩)
    have hmin : H ∩ E = H :=
      hm.eq_of_subset ⟨inter_subset_left.trans hK,hc.inter_right he,⟨x,hx,hxE⟩,
        fun a y hy => ⟨hs a y hy.1,hsE a y hy.2⟩⟩ inter_subset_left
    obtain ⟨v,hv,hvU⟩ := hu
    have hve : v ∈ H ∩ E := hmin.symm ▸ hv
    have hv' : shift 1 v ∈ Uᶜ := mem_iInter.mp hve.2 1
    have hv1 : shift 1 v = v := by ext t; simp [shift]
    exact hv' (hv1.symm ▸ hvU)
  obtain ⟨D,hD⟩ := hc.elim_finite_subcover _ (fun a => ho.preimage (shift_cont a)) cover
  refine ⟨D,fun x hx => ?_⟩
  obtain ⟨a,ha,hax⟩ := mem_iUnion₂.mp (hD hx)
  exact ⟨a,ha,hax⟩

variable [TopologicalSpace G] [Countable G]

omit [Group G] in
theorem small (hc : IsCompact H) (hn : H.Nonempty)
    {V : Set (G →ᵇ ℝ)} (hV : IsSeparable V) (hv : ∀ x ∈ H, ∃ v ∈ V, ⇑v = x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ U : Set (G → ℝ), IsOpen U ∧ (H ∩ U).Nonempty ∧
      ∀ x ∈ H ∩ U, ∀ y ∈ H ∩ U, ∀ t, dist (x t) (y t) ≤ ε := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hc
  have : Nonempty H := hn.to_subtype
  obtain ⟨D,_,hD,hd⟩ := hV.exists_countable_dense_subset
  have : Countable D := hD.to_subtype
  let E (d : D) : Set H := ⋂ t, {x | dist (x.val t) (d.val t) ≤ ε/2}
  have hE (d) : IsClosed (E d) := isClosed_iInter fun t =>
    isClosed_le (((continuous_apply t).comp continuous_subtype_val).dist continuous_const)
      continuous_const
  have hcov : ⋃ d, E d = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨v,hvV,hx⟩ := hv x.val x.prop
    obtain ⟨d,hdD,hdv⟩ := Metric.mem_closure_iff.mp (hd hvV) _ (half_pos he)
    refine mem_iUnion.mpr ⟨⟨d,hdD⟩,mem_iInter.mpr fun t => ?_⟩
    change dist (x.val t) (d t) ≤ ε/2
    rw [← hx]
    exact (BoundedContinuousFunction.dist_coe_le_dist t).trans hdv.le
  obtain ⟨d,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hE hcov
  obtain ⟨U,ho,hu⟩ := isOpen_induced_iff.mp (show IsOpen (interior (E d)) from isOpen_interior)
  have hh (y : G → ℝ) (hy : y ∈ H ∩ U) (t : G) : dist (y t) (d.val t) ≤ ε/2 := by
    have h : (⟨y,hy.1⟩ : H) ∈ interior (E d) := by rw [← hu]; exact hy.2
    exact mem_iInter.mp (interior_subset h) t
  rw [← hu] at hx
  refine ⟨U,ho,⟨x.val,x.prop,hx⟩,fun y hy z hz t => ?_⟩
  exact (dist_triangle_right (y t) (z t) (d.val t)).trans
    ((add_le_add (hh y hy t) (hh z hz t)).trans_eq (add_halves ε))

/-- Every nonconstant point has a finite collection of right shifts which
simultaneously lower at least one sample at each argument. -/
theorem low (hm : Minimal (· ∈ pieces K) H)
    {V : Set (G →ᵇ ℝ)} (hV : IsSeparable V) (hv : ∀ x ∈ H, ∃ v ∈ V, ⇑v = x)
    {x : G → ℝ} (hx : x ∈ H) {s : G} {c : ℝ} (hl : x s < c) :
    ∃ F : Finset G, ∀ t, ∃ a ∈ F, x (t*a) ≤ c := by
  classical
  obtain ⟨_,hc,hn,hs⟩ := hm.prop
  obtain ⟨U,ho,hu,hd⟩ := small hc hn hV hv _ (sub_pos.mpr hl)
  obtain ⟨D,hD⟩ := returns hm ho hu
  obtain ⟨b,_,hb⟩ := hD x hx
  refine ⟨D.image (fun a => a⁻¹ * b),fun t => ?_⟩
  have hy := hs (t⁻¹*s) x hx
  obtain ⟨a,ha,haz⟩ := hD _ hy
  refine ⟨_,Finset.mem_image_of_mem _ ha,?_⟩
  have h := hd _ ⟨hs b x hx,hb⟩ _ ⟨hs a _ hy,haz⟩ (t*a⁻¹)
  simp only [shift,Real.dist_eq,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left] at h
  linarith [le_abs_self (x (t*(a⁻¹*b)) - x s)]

end Szemeredi.Amenable.Ryll
