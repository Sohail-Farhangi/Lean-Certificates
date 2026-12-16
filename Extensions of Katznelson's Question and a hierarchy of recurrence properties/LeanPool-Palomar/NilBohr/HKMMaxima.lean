module

public import NilBohr.HKMLift
public import Mathlib.Topology.TietzeExtension

/-!
# A local continuous gauge for a free compact abelian Lie action

A Tietze extension supplies coordinates h(x,y) agreeing with the logarithm
if y is a small shift of x. For nearby x,y we maximize in each coordinate
the function h(x,(-k)·y) + k − ‖h(x,(-k)·y)‖, with k in a fixed closed
ball. At y=x the maximum is attained only at zero. Thus all maximizers
are interior for y near x, and a small vertical change of y translates
the maxima exactly. This construction avoids choosing local sections.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Metric Filter

variable {X Z K ι : Type} [TopologicalSpace Z] [TopologicalSpace K]

/-- A continuous compactly parametrized family has a continuous maximum. -/
theorem continuous_maximum [CompactSpace K] [Nonempty K] (f : Z → K → ℝ)
    (hc : Continuous (uncurry f)) :
    ∃ g : Z → ℝ, Continuous g ∧ ∀ z, (∀ k, f z k ≤ g z) ∧ ∃ k, g z = f z k := by
  have h (z : Z) : ∃ k : K, ∀ i, f z i ≤ f z k := by
    have hfc : Continuous (f z) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨k,_,hk⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hfc.continuousOn
    exact ⟨k,fun i => hk (mem_univ i)⟩
  choose k hk using h
  let g := fun z => f z (k z)
  refine ⟨g,?_,fun z => ⟨hk z,k z,rfl⟩⟩
  apply continuous_iff_isClosed.mpr
  intro S hS
  let D := {p : Z × K | f p.1 p.2 ∈ S ∧ ∀ i, f p.1 i ≤ f p.1 p.2}
  have hd : IsClosed D :=
    (hS.preimage hc).inter (forall_closed fun i => isClosed_le
      (hc.comp (continuous_fst.prodMk (continuous_const (y := i)))) hc)
  have he : g ⁻¹' S = Prod.fst '' D := by
    ext z
    constructor
    · exact fun hz => ⟨(z,k z),⟨hz,hk z⟩,rfl⟩
    · rintro ⟨⟨z,i⟩,⟨hi,hm⟩,rfl⟩
      have hzi : g z = f z i := le_antisymm (hm (k z)) (hk z i)
      change g z ∈ S
      rw [hzi]
      exact hi
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hd

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] {d : ℕ}
    {T : X ≃ₜ X} {H : FiniteOrder T d}

noncomputable def shiftBy (L : LocalChart (FiberGroup H) ι) (k : ι → ℝ) (x : X) :=
  act (L.q k) x

theorem shiftBy_cont (L : LocalChart (FiberGroup H) ι) :
    Continuous (uncurry (shiftBy L)) :=
  act_cont.comp ((L.continuous.comp continuous_fst).prodMk continuous_snd)

theorem shiftBy_zero (L : LocalChart (FiberGroup H) ι) (x : X) : shiftBy L 0 x = x := by
  rw [shiftBy,map_zero,act_zero]

theorem shiftBy_add (L : LocalChart (FiberGroup H) ι) (a b : ι → ℝ) (x : X) :
    shiftBy L (a+b) x = shiftBy L a (shiftBy L b x) := by
  rw [shiftBy,map_add,act_add]
  rfl

variable [Fintype ι]

/-- Tietze extension of the logarithm along a neighborhood inside the
relation of belonging to a common fiber. -/
theorem extend_log (L : LocalChart (FiberGroup H) ι) :
    ∃ r : ℝ, 0 < r ∧ ∃ h : C(X × X,ι → ℝ),
      ∀ x : X, ∀ k : ι → ℝ, ‖k‖ ≤ r → h (x,shiftBy L k x) = k := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (L.e.open_source.mem_nhds L.source)
  let B := closedBall (0 : ι → ℝ) r
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let j := fun p : X × B => (p.1,shiftBy L p.2.val p.1)
  have hj : Continuous j := continuous_fst.prodMk ((shiftBy_cont L).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))
  have hinj : Injective j := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    have ha : L.q a = L.q b := act_free he
    rw [L.agree] at ha
    exact Prod.ext rfl (Subtype.ext (L.e.injOn (hs a.2) (hs b.2) ha))
  let f : C(X × B,ι → ℝ) := ⟨fun p => p.2.val,continuous_subtype_val.comp continuous_snd⟩
  obtain ⟨h,he⟩ := f.exists_extension' (hj.isClosedEmbedding hinj)
  refine ⟨r,hr,h,?_⟩
  intro x k hk
  have hb : k ∈ B := by simpa [B,mem_closedBall] using hk
  exact congrFun he (x,⟨k,hb⟩)

noncomputable def score (L : LocalChart (FiberGroup H) ι) (h : C(X × X,ι → ℝ))
    (p : X × X) (k : ι → ℝ) (i : ι) : ℝ :=
  let v := h (p.1,shiftBy L (-k) p.2)
  v i + k i - ‖v‖

theorem score_cont (L : LocalChart (FiberGroup H) ι) (h : C(X × X,ι → ℝ)) (i : ι) :
    Continuous (fun p : (X × X) × (ι → ℝ) => score L h p.1 p.2 i) := by
  have hc : Continuous (fun p : (X × X) × (ι → ℝ) =>
      h (p.1.1,shiftBy L (-p.2) p.1.2)) :=
    h.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((shiftBy_cont L).comp (continuous_snd.neg.prodMk (continuous_snd.comp continuous_fst))))
  exact (((continuous_apply i).comp hc).add
    ((continuous_apply i).comp continuous_snd)).sub hc.norm

theorem score_move (L : LocalChart (FiberGroup H) ι) (h : C(X × X,ι → ℝ))
    (x y : X) (k b : ι → ℝ) (i : ι) :
    score L h (x,shiftBy L b y) (k+b) i = score L h (x,y) k i + b i := by
  simp only [score,← shiftBy_add,show -(k + b) + b = -k by abel,Pi.add_apply]
  ring


/-- A coordinate function that transforms by addition on nearby fibers. -/
theorem local_coordinates (L : LocalChart (FiberGroup H) ι) :
    ∃ f : C(X × X,ι → ℝ), (∀ x, f (x,x) = 0) ∧
    ∃ U : Set (X × X), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧
    ∃ W ∈ 𝓝 (0 : FiberGroup H), ∀ x y z, (x,y) ∈ U → (x,z) ∈ U →
      ∀ b ∈ W, z = act b y → L.q (f (x,z)) = L.q (f (x,y)) + b := by
  obtain ⟨r,hr,h,he⟩ := extend_log L
  let B := closedBall (0 : ι → ℝ) r
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  have h0 : (0 : ι → ℝ) ∈ B := by simpa [B,mem_closedBall] using hr.le
  let : Nonempty B := ⟨⟨0,h0⟩⟩
  have hnorm (k : B) : ‖k.val‖ ≤ r := by simpa only [dist_zero_right] using mem_closedBall.mp k.2
  have hdiag (x : X) (k : B) (i : ι) : score L h (x,x) k.val i = -‖k.val‖ := by
    have hh := he x (-k.val) (by rw [norm_neg]; exact hnorm k)
    simp [score,hh]
  have hm (i : ι) : ∃ g : X × X → ℝ, Continuous g ∧ ∀ p,
      (∀ k : B, score L h p k.val i ≤ g p) ∧ ∃ k : B, g p = score L h p k.val i :=
    continuous_maximum (fun p (k : B) => score L h p k.val i)
      ((score_cont L h i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  choose g hgc hg using hm
  let f : C(X × X,ι → ℝ) := ⟨fun p i => g i p,continuous_pi hgc⟩
  have hf (x) (i) : g i (x,x) = 0 := by
    obtain ⟨k,hk⟩ := (hg i (x,x)).2
    have hzero := (hg i (x,x)).1 ⟨0,h0⟩
    rw [hdiag] at hzero
    rw [hdiag] at hk
    exact le_antisymm (hk.trans_le (neg_nonpos.mpr (norm_nonneg _))) (by simpa using hzero)
  let bad := fun i => {p : (X × X) × B |
    g i p.1 = score L h p.1 p.2.val i ∧ r / 2 ≤ ‖p.2.val‖}
  have hb (i) : IsClosed (bad i) :=
    (isClosed_eq ((hgc i).comp continuous_fst) ((score_cont L h i).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).inter
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm)
  let U := ⋂ i, (Prod.fst '' bad i)ᶜ
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    (isClosedMap_fst_of_compactSpace _ (hb i)).isOpen_compl
  have hu (x) : (x,x) ∈ U := by
    apply mem_iInter.mpr
    intro i
    rintro ⟨⟨p,k⟩,⟨h₁,h₂⟩,hp⟩
    change p = (x,x) at hp
    subst p
    change g i (x,x) = score L h (x,x) k.val i at h₁
    change r / 2 ≤ ‖k.val‖ at h₂
    rw [hf,hdiag] at h₁
    linarith
  have hsmall (p) (hp : p ∈ U) (i : ι) :
      ∃ k, ‖k‖ < r/2 ∧ g i p = score L h p k i := by
    obtain ⟨k,hk⟩ := (hg i p).2
    exact ⟨k.val,lt_of_not_ge (fun hn => (mem_iInter.mp hp i) ⟨(p,k),⟨hk,hn⟩,rfl⟩),hk⟩
  have hbound (p) (i) (k : ι → ℝ) (hkr : ‖k‖ ≤ r) :
      score L h p k i ≤ g i p :=
    (hg i p).1 ⟨k,by simpa [B,mem_closedBall] using hkr⟩
  have hzero : L.e 0 = 0 := (congrFun L.agree 0).symm.trans L.q.map_zero
  have ht : 0 ∈ L.e.target := hzero ▸ L.e.map_source L.source
  have hw : L.e.symm ⁻¹' ball 0 (r/2) ∈ 𝓝 0 := by
    apply (L.e.continuousAt_symm ht).preimage_mem_nhds
    rw [show L.e.symm 0 = 0 by rw [← hzero]; exact L.e.left_inv L.source]
    exact ball_mem_nhds _ (by positivity)
  refine ⟨f,fun x => funext (hf x),U,ho,hu,_,
    inter_mem (L.e.open_target.mem_nhds ht) hw,?_⟩
  intro x y z hy hz b hb hzy
  let a := L.e.symm b
  have ha : L.q a = b := (congrFun L.agree _).trans (L.e.right_inv hb.1)
  have hna : ‖a‖ < r/2 := by simpa [dist_zero_right] using mem_ball.mp hb.2
  have hez : z = shiftBy L a y := by rw [shiftBy,ha,hzy]
  have hfe : f (x,z) = f (x,y) + a := by
    funext i
    change g i (x,z) = g i (x,y) + a i
    obtain ⟨k,hk,hky⟩ := hsmall _ hy i
    obtain ⟨l,hl,hlz⟩ := hsmall _ hz i
    have h₁ := hbound (x,z) i (k+a) ((norm_add_le _ _).trans (by linarith))
    have h₂ := hbound (x,y) i (l-a) ((norm_sub_le _ _).trans (by linarith))
    have h₃ := score_move L h x y (l-a) a i
    rw [← hez,sub_add_cancel,← hlz] at h₃
    rw [hez,score_move,← hez,← hky] at h₁
    linarith
  rw [hfe,map_add,ha]

end NilBohr.HKM
