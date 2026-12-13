module

public import Szemeredi.TreeLaw

/-! # The one-site law and range of dependence of strict local minima -/
@[expose] public section
noncomputable section
open Set FreeGroup MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
namespace Szemeredi.Tree

variable {Ω G ι α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]

def first (i : ι) : Set (ι → ℝ) := {f | ∀ j, i ≠ j → f i < f j}

theorem first_meas [Countable ι] (i : ι) : MeasurableSet (first i) := by
  have he : first i = ⋂ j, ⋂ _ : i ≠ j, {f : ι → ℝ | f i < f j} := by
    ext f
    simp [first]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem no_tie {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g μ) (hl : μ.map g = ν) :
    ∀ᵐ ω ∂μ, f ω ≠ g ω := by
  apply (measure_eq_zero_iff_ae_notMem (μ := μ)
    (s := (fun ω => (f ω,g ω)) ⁻¹' diagonal ℝ)).mp
  rw [← Measure.map_apply (hf.prodMk hg) measurableSet_diagonal,
    h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,hl,
    Measure.prod_apply measurableSet_diagonal]
  have he (x : ℝ) : Prod.mk x ⁻¹' diagonal ℝ = {x} := by
    ext y
    exact eq_comm
  simp [he]

/-- A vector of independent, identically distributed atomless labels has
a uniform location of its minimum. -/
theorem first_mass [Fintype ι] (U : ι → Ω → ℝ) (hm : ∀ i, Measurable (U i))
    (hi : iIndepFun U μ) (hl : ∀ i, μ.map (U i) = ν) (a : ι) :
    μ.real ((fun ω i => U i ω) ⁻¹' first a) = 1 / Fintype.card ι := by
  classical
  let E (i : ι) := (fun ω j => U j ω) ⁻¹' first i
  have hmE (i : ι) : MeasurableSet (E i) := (first_meas i).preimage (Measurable.of_eval hm)
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω h h' => (h j hij).asymm (h' i hij.symm)
  have hnt : ∀ᵐ ω ∂μ, ∀ i j, i ≠ j → U i ω ≠ U j ω := by
    simp only [ae_all_iff]
    exact fun i j hij => no_tie (hm i) (hm j) (hi.indepFun hij) (hl j)
  have hfull : (⋃ i, E i) =ᵐ[μ] Set.univ := by
    filter_upwards [hnt] with ω hω
    obtain ⟨i,_,hi'⟩ := Finset.univ.exists_min_image (fun j => U j ω)
      ⟨a,Finset.mem_univ _⟩
    exact propext ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr ⟨i,
      fun j hij => lt_of_le_of_ne (hi' j (Finset.mem_univ _)) (hω i j hij)⟩⟩
  have hv (e : Equiv.Perm ι) :
      μ.real ((fun ω j => U (e j) ω) ⁻¹' first a) =
        (Measure.pi (fun _ : ι => ν)).real (first a) := by
    have hvec := (hi.precomp e.injective).map_fun_eq_pi_map
      (fun j => (hm (e j)).aemeasurable)
    simp only [hl] at hvec
    exact (show MeasurePreserving (fun ω j => U (e j) ω) μ (Measure.pi (fun _ : ι => ν)) from
      ⟨Measurable.of_eval (fun j => hm (e j)),hvec⟩).measureReal_preimage
        (first_meas a).nullMeasurableSet
  have he (i : ι) : μ.real (E i) = μ.real (E a) := by
    let e := Equiv.swap a i
    have he' : E i = (fun ω j => U (e j) ω) ⁻¹' first a := by
      ext ω
      have hea : e a = i := Equiv.swap_apply_left _ _
      change (∀ j, i ≠ j → U i ω < U j ω) ↔ ∀ j, a ≠ j → U (e a) ω < U (e j) ω
      rw [← hea]
      exact ⟨fun h j hj => h _ (e.injective.ne hj),fun h j hj => by
        obtain ⟨k,rfl⟩ := e.surjective j
        exact h k (fun heq => hj (congrArg e heq))⟩
    rw [he']
    exact (hv e).trans (hv 1).symm
  have hs := measureReal_congr hfull
  rw [measureReal_iUnion_fintype hd hmE] at hs
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  simpa [E] using hs

abbrev Site (α : Type*) := Option (α × Bool)

def offset : Site α → FreeGroup α
  | none => 1
  | some (a,true) => FreeGroup.of a
  | some (a,false) => (FreeGroup.of a)⁻¹

theorem offset_inj : Function.Injective (offset (α := α)) := by
  classical
  intro i j h
  have h' := congrArg FreeGroup.toWord h
  rcases i with _|⟨a,_|_⟩ <;> rcases j with _|⟨b,_|_⟩ <;>
    simp [offset,FreeGroup.toWord_inv,FreeGroup.invRev] at h' ⊢ <;> exact h'

def sample (U : FreeGroup α → Ω → ℝ) (x : FreeGroup α) (ω : Ω) (j : Site α) :=
  U (offset j * x) ω

def selected (U : FreeGroup α → Ω → ℝ) (x : FreeGroup α) : Set Ω :=
  {ω | x ∈ minima (fun y => U y ω)}

omit [MeasurableSpace Ω] in
theorem selected_eq (U : FreeGroup α → Ω → ℝ) (x : FreeGroup α) :
    selected U x = sample U x ⁻¹' first none := by
  ext ω
  change (∀ a, U x ω < U (of a*x) ω ∧ U x ω < U ((of a)⁻¹*x) ω) ↔
    ∀ j, none ≠ j → U (offset none*x) ω < U (offset j*x) ω
  rw [show (offset none : FreeGroup α) = 1 from rfl, one_mul]
  constructor
  · rintro h (_|⟨a,_|_⟩) hj
    · exact (hj rfl).elim
    · exact (h a).2
    · exact (h a).1
  · exact fun h a => ⟨h (some (a,true)) (by simp),h (some (a,false)) (by simp)⟩

variable [Fintype α] {U : FreeGroup α → Ω → ℝ}

theorem selected_meas (hm : ∀ x, Measurable (U x)) (x : FreeGroup α) :
    MeasurableSet (selected U x) := by
  rw [selected_eq]
  exact (first_meas none).preimage (Measurable.of_eval (fun _ => hm _))

theorem selected_mass (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = ν) (x : FreeGroup α) :
    μ.real (selected U x) = 1 / (Fintype.card (Site α) : ℝ) := by
  rw [selected_eq]
  have hj : Function.Injective (fun j : Site α => offset j * x) :=
    fun _ _ h => offset_inj (mul_right_cancel h)
  exact first_mass (fun j : Site α => U (offset j * x)) (fun _ => hm _)
    (hi.precomp hj) (fun _ => hl _) none

/-- A set of at most 25 possible dependent centres for two generators.
This deliberately allows repeated offsets and uses no exact growth formula. -/
def near [DecidableEq α] (x : FreeGroup α) : Finset (FreeGroup α) :=
  (Finset.univ : Finset (Site α × Site α)).image
    (fun p => (offset p.2)⁻¹ * (offset p.1*x))

theorem near_card [DecidableEq α] (x : FreeGroup α) :
    (near x).card ≤ Fintype.card (Site α) ^ 2 := by
  unfold near
  apply Finset.card_image_le.trans
  simp [sq]

omit [IsProbabilityMeasure μ] in
theorem selected_pair [DecidableEq α] (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (x y : FreeGroup α) (hy : y ∉ near x) :
    μ.real (selected U x ∩ selected U y) = μ.real (selected U x) * μ.real (selected U y) := by
  let W (z : FreeGroup α) := Set.range (fun i : Site α => offset i*z)
  have hd : Disjoint (W x) (W y) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    exact hy (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,by simpa using
      (inv_mul_eq_iff_eq_mul.mpr hj.symm : (offset j)⁻¹ * (offset i*x) = y)⟩)
  let obs (z : FreeGroup α) (u : W z → ℝ) (i : Site α) :=
    u ⟨offset i*z,⟨i,rfl⟩⟩
  have hobs (z : FreeGroup α) : Measurable (obs z) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have h' : IndepFun (sample U x) (sample U y) μ :=
    (hi.indepFun_set _ _ hd hm).comp (hobs x) (hobs y)
  rw [selected_eq,selected_eq,measureReal_def,measureReal_def,measureReal_def,
    h'.measure_inter_preimage_eq_mul _ _ (first_meas none) (first_meas none),
    ENNReal.toReal_mul]

end Szemeredi.Tree
