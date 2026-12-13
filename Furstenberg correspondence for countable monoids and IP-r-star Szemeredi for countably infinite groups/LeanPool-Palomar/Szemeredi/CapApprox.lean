module

public import Szemeredi.CapDensity

/-! # Boundary circles and finite convex approximation of the cap majorant -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi.Cap

theorem boundary_null {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    sigma {p | height p = c} = 0 := by
  have he : {p | height p = c} = {p | c ≤ height p} \ cap c := by
    ext p
    change height p = c ↔ c ≤ height p ∧ ¬ c < height p
    rw [not_lt,← le_antisymm_iff,eq_comm]
  have hs : cap c ⊆ {p | c ≤ height p} := fun p h => le_of_lt (show c < height p from h)
  rw [he,← measureReal_eq_zero_iff,measureReal_sdiff hs (cap_open c).measurableSet,sub_eq_zero]
  apply le_antisymm _ (measureReal_mono hs)
  rw [cap_area hc hc']
  by_contra! h
  have hmax : max (-1) (1-2*sigma.real {p | c ≤ height p}) < c := max_lt hc (by linarith)
  obtain ⟨b,hb,hb'⟩ := exists_between hmax
  have hu := measureReal_mono (μ := sigma)
    (show {p | c ≤ height p} ⊆ cap b from fun _ hp => hb'.trans_le hp)
  rw [cap_area (max_lt_iff.mp hb).1 (hb'.trans hc')] at hu
  linarith [(max_lt_iff.mp hb).2]

/-- Disjoint measurable refinement of a finite open cover. -/
theorem partition (L : Finset F) (U : F → Set S) (ho : ∀ g, IsOpen (U g)) :
    ∃ A : F → Set S, (∀ g ∈ L, MeasurableSet (A g) ∧ A g ⊆ U g) ∧
      (L : Set F).PairwiseDisjoint A ∧ (⋃ g ∈ L, A g) = ⋃ g ∈ L, U g := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨U,fun g _ => ⟨(ho g).measurableSet,Subset.rfl⟩,by simp,rfl⟩
  | @insert a L ha ih =>
    obtain ⟨A,hA,hd,he⟩ := ih
    let V := ⋃ g ∈ L, U g
    have hv : IsOpen V := isOpen_iUnion fun g => isOpen_iUnion fun _ => ho g
    let D (g : F) := if g = a then U a \ V else A g
    have hda : D a = U a \ V := by simp [D]
    have hD (g : F) (hg : g ∈ L) : D g = A g :=
      by simp [D,show g ≠ a from fun h => ha (h ▸ hg)]
    have he' : (⋃ g ∈ L, D g) = V := by
      refine Eq.trans ?_ he
      exact iUnion_congr fun g => iUnion_congr fun hg => hD g hg
    refine ⟨D,?_,?_,?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl|hg
      · rw [hda]
        exact ⟨(ho _).measurableSet.diff hv.measurableSet,sdiff_subset⟩
      rw [hD _ hg]
      exact hA _ hg
    · rw [Finset.coe_insert]
      have hp : (L : Set F).PairwiseDisjoint D := hd.mono_on (fun g hg => (hD g hg).le)
      apply hp.insert
      intro g hg _
      rw [hda,hD _ hg]
      exact disjoint_sdiff_left.mono_right
        ((hA g hg).2.trans (show U g ⊆ V from fun _ hy => mem_iUnion₂.mpr ⟨g,hg,hy⟩))
    · rw [Finset.set_biUnion_insert,Finset.set_biUnion_insert,hda,he',sdiff_union_self]

/-- Uniform integration in the first variable by a finite convex sum of
samples at orbit points. The second variable is an arbitrary point of the sphere. -/
theorem sample_centres (P : S → S → ℝ) (hP : Continuous (Function.uncurry P))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Finset F) (p : F → ℝ), (∀ g, 0 ≤ p g) ∧ ∑ g ∈ L, p g = 1 ∧
      ∀ x, ∑ g ∈ L, p g * P (act g⁻¹ north) x ≤ (∫ y, P y x ∂sigma) + ε := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hP) ε hε
  let U g := Metric.ball (act g⁻¹ north) δ
  have ho (g : F) : IsOpen (U g) := Metric.isOpen_ball
  have hc : (univ : Set S) ⊆ ⋃ g, U g := by
    intro y _
    obtain ⟨_,hy,g,rfl⟩ := mem_closure_iff.mp (dense_orbit y)
      (Metric.ball y δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
    refine mem_iUnion.mpr ⟨g⁻¹,?_⟩
    unfold U
    rw [inv_inv,Metric.mem_ball,dist_comm]
    exact hy
  obtain ⟨L,hL⟩ := isCompact_univ.elim_finite_subcover U ho hc
  obtain ⟨A,hA,hd,he⟩ := partition L U ho
  rw [eq_univ_of_univ_subset hL] at he
  refine ⟨L,fun g => sigma.real (A g),fun g => measureReal_nonneg,?_,?_⟩
  · rw [← measureReal_biUnion_finset hd (fun g hg => (hA g hg).1),he,probReal_univ]
  intro x
  let f (g : F) := (A g).indicator (fun _ => P (act g⁻¹ north) x)
  have hf (g : F) (hg : g ∈ L) : Integrable (f g) sigma :=
    (integrable_const _).indicator (hA g hg).1
  have hv (y : S) : ∑ g ∈ L, f g y ≤ P y x + ε := by
    obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp (show y ∈ ⋃ g ∈ L, A g by rw [he]; exact mem_univ _)
    rw [Finset.sum_eq_single_of_mem a ha]
    · have hx : dist (y,x) (act a⁻¹ north,x) < δ := by
        rw [Prod.dist_eq]
        exact max_lt ((hA a ha).2 hy) (by simp [hδ])
      have hdiff := hu hx
      rw [Real.dist_eq,abs_sub_lt_iff] at hdiff
      unfold f
      rw [indicator_of_mem hy]
      exact (sub_le_iff_le_add'.mp hdiff.2.le)
    · intro g hg hga
      exact indicator_of_notMem (Set.disjoint_left.mp (hd ha hg hga.symm) hy) _
  have hi : Integrable (fun y => P y x) sigma :=
    (hP.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_finsetSum L hf) (hi.add (integrable_const ε)) hv
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum L hf,integral_add hi (integrable_const ε),integral_const,
    probReal_univ,one_smul] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro g hg
  unfold f
  rw [integral_indicator_const _ (hA g hg).1,smul_eq_mul]

/-- The finite convex upper approximation in the spherical-cap example.
The sample weights are independent of the input point of the sphere. -/
theorem finite_approximation {c ε : ℝ} (hc : -1 < c) (hc' : c < 1) (hε : 0 < ε) :
    ∃ f : S → ℝ, Continuous f ∧ (∀ x, (cap c).indicator (1 : S → ℝ) x ≤ f x) ∧
      (∫ x, f x ∂sigma) < sigma.real (cap c) + ε ∧
      ∃ (L : Finset F) (p : F → ℝ), (∀ g, 0 ≤ p g) ∧ ∑ g ∈ L, p g = 1 ∧
        ∀ x, ∑ g ∈ L, p g * f (act g x) < sigma.real (cap c) + 2*ε := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show max (-1) (c-2*ε) < c from max_lt hc (by linarith))
  have harea : sigma.real (cap b) < sigma.real (cap c) + ε := by
    rw [cap_area (max_lt_iff.mp hb).1 (hb'.trans hc'),cap_area hc hc']
    linarith [(max_lt_iff.mp hb).2]
  refine ⟨kernel b c north,kernel_cont _ _ _,?_,(average_le hb' north).trans_lt harea,?_⟩
  · intro x
    by_cases hx : x ∈ cap c
    · have h := kernel_one hb' 1 x (by simpa [act_one] using hx)
      rw [act_one] at h
      rw [indicator_of_mem hx,h]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact kernel_nonneg _ _ _ _
  have hcont : Continuous (Function.uncurry (kernel b c)) := by
    unfold Function.uncurry kernel dot
    fun_prop
  obtain ⟨L,p,hp,hL,hv⟩ := sample_centres _ hcont hε
  refine ⟨L,p,hp,hL,fun x => ?_⟩
  have he (g : F) : kernel b c north (act g x) = kernel b c (act g⁻¹ north) x := by
    unfold kernel
    rw [dot_north,act_height]
  simp only [he]
  apply (hv x).trans_lt
  have hu : (∫ y, kernel b c y x ∂sigma) ≤ sigma.real (cap b) := by
    simp only [kernel_symm b c _ x]
    exact average_le hb' x
  linarith

end Szemeredi.Cap
