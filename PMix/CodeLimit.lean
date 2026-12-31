module

public import PMix.Coding
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Separation.GDelta

/-!
# The coding map of a contracting family of inverse branches (§4)

The compact set is the closure of the section, not the ambient space.
This distinction permits a relatively open section of a hyperplane in
ordinary Euclidean coordinates. The forward images of the section are
disjoint, but their closures are allowed to touch. The strict inclusion
of every image of the closed section in the section itself is what puts
each infinite code inside every one of its own cylinders.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

namespace PMix.Tree

/-- Inverse branches on a section. Injectivity on the section is needed
to separate words that begin with the same letters. -/
structure Branches (A X : Type*) [MetricSpace X] where
  base : Set X
  branch : A → X → X
  nonempty : base.Nonempty
  compact : IsCompact (closure base)
  cont : ∀ i, ContinuousOn (branch i) (closure base)
  into : ∀ i, MapsTo (branch i) (closure base) base
  inj : ∀ i, InjOn (branch i) base
  sep : ∀ i j, i ≠ j → Disjoint (branch i '' base) (branch j '' base)

namespace Branches

variable {A X : Type*} [MetricSpace X] (S : Branches A X)

/-- The first letter acts last on the input point. -/
def act : List A → X → X
  | [] => id
  | i :: w => S.branch i ∘ act w

theorem act_append (v w : List A) : S.act (v ++ w) = S.act v ∘ S.act w := by
  induction v with
  | nil => rfl
  | cons i v ih => rw [List.cons_append, act, ih, act]; rfl

theorem act_maps (w : List A) : MapsTo (S.act w) (closure S.base) (closure S.base) := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact ((S.into i).comp ih).mono_right subset_closure

theorem act_cont (w : List A) : ContinuousOn (S.act w) (closure S.base) := by
  induction w with
  | nil => exact continuousOn_id
  | cons i w ih => exact (S.cont i).comp ih (S.act_maps w)

/-- The open-section cylinder of a finite word. -/
def U (w : List A) : Set X := S.act w '' S.base

@[simp] theorem U_nil : S.U [] = S.base := by simp [U, act]

theorem U_cons (i : A) (w : List A) : S.U (i :: w) = S.branch i '' S.U w := by
  rw [U, act, image_comp, U]

theorem U_subset (w : List A) : S.U w ⊆ S.base := by
  induction w with
  | nil => exact S.U_nil.subset
  | cons i w ih =>
    rw [U_cons]
    exact image_subset_iff.mpr (fun _ hx ↦ S.into i (subset_closure (ih hx)))

theorem U_disjoint {v w : List A} (hlen : v.length = w.length) (hne : v ≠ w) :
    Disjoint (S.U v) (S.U w) := by
  induction v generalizing w with
  | nil =>
    have hw : w = [] := List.length_eq_zero_iff.mp hlen.symm
    exact False.elim (hne hw.symm)
  | cons i v ih =>
    cases w with
    | nil => simp at hlen
    | cons j w =>
      rw [U_cons, U_cons]
      by_cases hij : i = j
      · subst j
        have hd := ih (Nat.succ.inj hlen) (fun h ↦ hne (congrArg (List.cons i) h))
        apply disjoint_left.mpr
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
        have hxy := S.inj i (S.U_subset w hy) (S.U_subset v hx) he
        exact disjoint_left.mp hd hx (hxy ▸ hy)
      · exact (S.sep i j hij).mono (image_mono (S.U_subset v)) (image_mono (S.U_subset w))

/-- The image of the closed section. -/
def closedImage (w : List A) : Set X := S.act w '' closure S.base

theorem compact_closedImage (w : List A) : IsCompact (S.closedImage w) :=
  S.compact.image_of_continuousOn (S.act_cont w)

theorem closedImage_append_subset (w : List A) (i : A) :
    S.closedImage (w ++ [i]) ⊆ S.U w := by
  rw [closedImage, act_append, image_comp, U]
  exact image_mono (S.into i).image_subset

/-- Cantor intersection first gives membership in all closed-section
images. Moving one step deeper gives membership in the open-section images. -/
theorem exists_code (ω : ℕ → A) : ∃ x, ∀ n, x ∈ S.U (word ω n) := by
  let T (n : ℕ) := S.closedImage (word ω n)
  have hstep (n : ℕ) : T (n+1) ⊆ S.U (word ω n) := S.closedImage_append_subset _ _
  have hdec (n : ℕ) : T (n+1) ⊆ T n := (hstep n).trans (image_mono subset_closure)
  have hne (n : ℕ) : (T n).Nonempty := S.nonempty.closure.image _
  have hc (n : ℕ) : IsCompact (T n) := S.compact_closedImage _
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    hdec hne (hc 0) (fun n ↦ (hc n).isClosed)
  exact ⟨x, fun n ↦ hstep n (mem_iInter.mp hx (n+1))⟩

def code (ω : ℕ → A) : X := (S.exists_code ω).choose

theorem code_mem (ω : ℕ → A) (n : ℕ) : S.code ω ∈ S.U (word ω n) :=
  (S.exists_code ω).choose_spec n

theorem code_mem_base (ω : ℕ → A) : S.code ω ∈ S.base :=
  S.U_subset _ (S.code_mem ω 0)

/-- Faithfulness holds on every path, before deleting forbidden words. -/
theorem faithful (ω : ℕ → A) (w : List A) : S.code ω ∈ S.U w ↔ ω ∈ cyl w := by
  change S.code ω ∈ S.U w ↔ word ω w.length = w
  constructor
  · intro hw
    by_contra hn
    exact disjoint_left.mp (S.U_disjoint (length_word ω w.length) hn)
      (S.code_mem ω w.length) hw
  · intro hw
    exact hw ▸ S.code_mem ω w.length

/-- A relatively open section of a compact closure is σ-compact. -/
theorem sigmaCompact_of_relative_open {O : Set X} (ho : IsOpen O)
    (he : S.base = closure S.base ∩ O) : IsSigmaCompact S.base := by
  obtain ⟨V, hV, hcov⟩ := ho.isClosed_compl.isGδ.eq_iInter_nat
  refine ⟨fun n ↦ closure S.base ∩ (V n)ᶜ, fun n ↦ S.compact.inter_right
    (hV n).isClosed_compl, ?_⟩
  rw [← inter_iUnion, ← compl_iInter, ← hcov, compl_compl, ← he]

theorem U_measurable [MeasurableSpace X] [BorelSpace X]
    (hs : IsSigmaCompact S.base) (w : List A) : MeasurableSet (S.U w) := by
  obtain ⟨V,hV,he⟩ := hs.image_of_continuousOn ((S.act_cont w).mono subset_closure)
  rw [U, ← he]
  exact MeasurableSet.iUnion fun n ↦ (hV n).measurableSet

variable {M a : ℝ}

/-- Exponential diameter control, with the exponent in the same units as
the dimension estimate in `Coding`. -/
def Shrinks (M a : ℝ) : Prop :=
  ∀ w : List A, 0 < w.length →
    ediam (S.U w) ≤ ENNReal.ofReal (M * Real.exp (-a * w.length))

/-- The contracting quantity need not be the ambient distance. For example
one may first dominate Euclidean distance by a fixed multiple of a Hilbert
distance and take that multiple of the Hilbert distance for `ρ`. -/
theorem shrinks_of_contraction (ρ : X → X → ℝ)
    (hdom : ∀ x ∈ S.base, ∀ y ∈ S.base, dist x y ≤ ρ x y)
    (hbound : ∀ x ∈ S.base, ∀ y ∈ S.base, ρ x y ≤ M)
    (hstep : ∀ i, ∀ x ∈ S.base, ∀ y ∈ S.base,
      ρ (S.branch i x) (S.branch i y) ≤ Real.exp (-a) * ρ x y) :
    S.Shrinks M a := by
  have h (w : List A) : ∀ x ∈ S.U w, ∀ y ∈ S.U w,
      ρ x y ≤ M * Real.exp (-a * w.length) := by
    induction w with
    | nil => simpa using hbound
    | cons i w ih =>
      rw [U_cons]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine (hstep i _ (S.U_subset w hx) _ (S.U_subset w hy)).trans ?_
      refine (mul_le_mul_of_nonneg_left (ih _ hx _ hy) (Real.exp_pos _).le).trans_eq ?_
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
      ring
  intro w _
  exact ediam_le_of_forall_dist_le fun x hx y hy ↦
    (hdom x (S.U_subset w hx) y (S.U_subset w hy)).trans (h w x hx y hy)

theorem shrinks_of_lipschitz
    (hbound : diam S.base ≤ M)
    (hstep : ∀ i, ∀ x ∈ S.base, ∀ y ∈ S.base,
      dist (S.branch i x) (S.branch i y) ≤ Real.exp (-a) * dist x y) :
    S.Shrinks M a := by
  apply S.shrinks_of_contraction dist (fun _ _ _ _ ↦ le_rfl) _ hstep
  exact fun _ hx _ hy ↦
    (dist_le_diam_of_mem (S.compact.isBounded.subset subset_closure) hx hy).trans hbound

theorem within_code (hs : S.Shrinks M a) (hM : 0 < M) (ω : ℕ → A)
    {n : ℕ} (hn : 0 < n) {x : X} (hx : x ∈ S.U (word ω n)) :
    dist x (S.code ω) ≤ M * Real.exp (-a * n) := by
  have hd := hs (word ω n) (by simpa only [length_word] using hn)
  rw [length_word] at hd
  exact (dist_le_diam_of_mem' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd) hx
    (S.code_mem ω n)).trans (ENNReal.toReal_le_of_le_ofReal
      (mul_pos hM (Real.exp_pos _)).le hd)

private theorem decay (M : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ M * Real.exp (-a * n)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-a)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  simpa only [mul_comm (-a), Real.exp_nat_mul, mul_zero] using h.const_mul M

/-- Approximate the limit by finite prefixes, allowing arbitrary moving
initial points of the section. -/
theorem tendsto_act (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a) (ω : ℕ → A)
    {x : ℕ → X} (hx : ∀ n, x n ∈ S.base) :
    Tendsto (fun n ↦ S.act (word ω n) (x n)) atTop (𝓝 (S.code ω)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_gt_atTop 0, (decay M ha).eventually (gt_mem_nhds hε)]
    with n hn he
  exact (S.within_code hs hM ω hn (mem_image_of_mem _ (hx n))).trans_lt he

theorem code_unique (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a) (ω : ℕ → A)
    {x : X} (hx : ∀ n, x ∈ S.U (word ω n)) : x = S.code ω := by
  by_contra hne
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    ((decay M ha).eventually (gt_mem_nhds (dist_pos.mpr hne)))).exists
  exact (S.within_code hs hM ω hn (hx n)).not_gt he

theorem code_injective : Function.Injective S.code := by
  intro ω η he
  funext n
  have hpre : ω ∈ cyl (word η n ++ [η n]) := by
    rw [← S.faithful, he]
    exact S.code_mem η (n+1)
  simpa only [length_word] using (mem_cyl_append.mp hpre).2

private theorem word_head (ω : ℕ → A) (n : ℕ) :
    word ω (n+1) = ω 0 :: word (fun k ↦ ω (k+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, ih, word]; rfl

theorem code_step (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a) (ω : ℕ → A) :
    S.code ω = S.branch (ω 0) (S.code (fun k ↦ ω (k+1))) := by
  symm
  apply S.code_unique hs hM ha
  intro n
  cases n with
  | zero =>
    rw [word, U_nil]
    exact S.into _ (subset_closure (S.code_mem_base _))
  | succ n =>
    rw [word_head, U_cons]
    exact mem_image_of_mem _ (S.code_mem _ _)

/-- The tail of a code is exactly the point obtained after decoding a
prefix, not merely a limit of compatible finite tails. -/
theorem code_shift (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a)
    (ω : ℕ → A) (n : ℕ) :
    S.code ω = S.act (word ω n) (S.code (fun k ↦ ω (n+k))) := by
  induction n with
  | zero => simp [word, act]
  | succ n ih =>
    rw [word, act_append, Function.comp_apply]
    refine ih.trans (congrArg (S.act (word ω n)) ?_)
    simpa only [act, Function.comp_apply, id_eq, Nat.add_zero, Nat.add_assoc,
      Nat.add_comm 1] using S.code_step hs hM ha (fun k ↦ ω (n+k))

theorem preimage_open (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a)
    {O : Set X} (ho : IsOpen O) :
    S.code ⁻¹' O = ⋃ w : List A, ⋃ (_ : S.U w ⊆ O), cyl w := by
  ext ω
  constructor
  · intro hω
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho (S.code ω) hω
    obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
      ((decay M ha).eventually (gt_mem_nhds hε))).exists
    have hsub : S.U (word ω n) ⊆ O := fun x hx ↦
      hball (mem_ball.mpr ((S.within_code hs hM ω hn hx).trans_lt he))
    exact mem_iUnion₂.mpr ⟨word ω n, hsub, by simp [cyl]⟩
  · intro hω
    obtain ⟨w, hw, hm⟩ := mem_iUnion₂.mp hω
    exact hw ((S.faithful ω w).mpr hm)

theorem continuous_code [TopologicalSpace A] [DiscreteTopology A]
    (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a) : Continuous S.code := by
  apply continuous_def.mpr
  intro O ho
  rw [S.preimage_open hs hM ha ho]
  exact isOpen_iUnion fun w ↦ isOpen_iUnion fun _ ↦ isOpen_cyl w

variable [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace X] [BorelSpace X]

theorem measurable_code [Countable A] (hs : S.Shrinks M a) (hM : 0 < M) (ha : 0 < a) :
    Measurable S.code := by
  apply measurable_of_isOpen
  intro O ho
  rw [S.preimage_open hs hM ha ho]
  exact MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_cyl w

/-- With the two volume estimates supplied, all other coding hypotheses
of the dimension bound follow directly from the branch data. -/
def toCoding [Fintype A] {D : Avoidance A} {E d : ℝ} (V : Measure X)
    {C r₀ b K : ℝ} (hC : 0 < C) (hr₀ : 0 < r₀) (hM : 0 < M)
    (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 < K)
    (hs : IsSigmaCompact S.base) (hd : S.Shrinks M a)
    (hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
      V (ball x r) ≤ ENNReal.ofReal (C * r ^ d))
    (hcost : ∀ w : List A, 0 < w.length → ENNReal.ofReal (E^w.length * D.W w) ≤
      ENNReal.ofReal (K * Real.exp (b * w.length)) * V (S.U w)) : D.Coding E d X where
  code := S.code
  meas := S.measurable_code hd hM ha
  V := V
  U := S.U
  C := C
  r₀ := r₀
  M := M
  a := a
  b := b
  K := K
  hC := hC
  hr₀ := hr₀
  hM := hM
  ha := ha
  hb := hb
  hK := hK
  hvol := hvol
  hm := fun w _ ↦ S.U_measurable hs w
  hd := fun _ _ _ hlen hne ↦ (S.U_disjoint hlen hne).aedisjoint
  hdiam := hd
  faithful := fun ω _ w _ ↦ S.faithful ω w
  hcost := hcost

end Branches
end PMix.Tree
