module

public import IET.LocalApproxLimit

/-!
# Width survival at a fixed minimal alphabet size

The variables kept in the compact box are endpoints, widths, and
areas (width times roof), not the possibly unbounded roofs. We
reconstruct a roof only for surviving letters; no area constraint is
imposed on the smaller chart used to contradict minimality.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set
open scoped Topology

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
  {K : ℕ → Layout ι} {R : ℕ → ι → ℝ} {m c : ℝ}

structure Accumulation (K : ℕ → Layout ι) (R : ℕ → ι → ℝ) where
  x : ι → ℝ
  y : ι → ℝ
  w : ι → ℝ
  area : ι → ℝ
  tx : ∀ i, Tendsto (fun n => (K n).x i) atTop (𝓝 (x i))
  ty : ∀ i, Tendsto (fun n => (K n).y i) atTop (𝓝 (y i))
  tw : ∀ i, Tendsto (fun n => (K n).w i) atTop (𝓝 (w i))
  ta : ∀ i, Tendsto (fun n => (K n).w i * R n i) atTop (𝓝 (area i))

theorem accumulation
    (hp : ∀ n i, 0 < R n i) (hm : ∀ n, ∑ i, (K n).w i * R n i = m) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Nonempty (Accumulation (K ∘ s) (R ∘ s)) := by
  let U := ι → Icc (0:ℝ) 1
  let V := ι → Icc (0:ℝ) m
  have ha (n : ℕ) (i : ι) : 0 ≤ (K n).w i * R n i :=
    mul_nonneg ((K n).pos i).le (hp n i).le
  let p (n : ℕ) : U × U × U × V :=
    (fun i => ⟨(K n).x i, ((K n).domain i).1, by
        linarith [((K n).domain i).2, (K n).pos i]⟩,
     fun i => ⟨(K n).y i, ((K n).target i).1, by
        linarith [((K n).target i).2, (K n).pos i]⟩,
     fun i => ⟨(K n).w i, ((K n).pos i).le, by
        linarith [((K n).domain i).1, ((K n).domain i).2]⟩,
     fun i => ⟨(K n).w i * R n i, ha n i, by
        exact (Finset.single_le_sum (f := fun j => (K n).w j * R n j)
          (fun j _ => ha n j) (Finset.mem_univ i)).trans_eq (hm n)⟩)
  obtain ⟨v,s,hs,he⟩ := CompactSpace.tendsto_subseq p
  have ht {a : ℝ} (u : ℕ → ι → Icc (0:ℝ) a) (z : ι → Icc (0:ℝ) a)
      (hu : Tendsto u atTop (𝓝 z)) (i : ι) :
      Tendsto (fun n => (u n i : ℝ)) atTop (𝓝 (z i : ℝ)) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_apply i).tendsto z |>.comp hu)
  exact ⟨s,hs,⟨fun i => v.1 i,fun i => v.2.1 i,fun i => v.2.2.1 i,fun i => v.2.2.2 i,
    ht (fun n => (p (s n)).1) v.1 he.fst_nhds,
    ht (fun n => (p (s n)).2.1) v.2.1 he.snd_nhds.fst_nhds,
    ht (fun n => (p (s n)).2.2.1) v.2.2.1 he.snd_nhds.snd_nhds.fst_nhds,
    ht (fun n => (p (s n)).2.2.2) v.2.2.2 he.snd_nhds.snd_nhds.snd_nhds⟩⟩

namespace Accumulation

variable (A : Accumulation K R)

theorem nonneg (i : ι) : 0 ≤ A.w i :=
  ge_of_tendsto' (A.tw i) fun n => ((K n).pos i).le

theorem sum : ∑ i, A.w i = 1 :=
  tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ => A.tw i) <|
    tendsto_const_nhds.congr' (.of_forall fun n => (K n).sum.symm)

theorem domain (i : ι) : 0 ≤ A.x i ∧ A.x i + A.w i ≤ 1 :=
  ⟨ge_of_tendsto' (A.tx i) fun n => ((K n).domain i).1,
   le_of_tendsto' ((A.tx i).add (A.tw i)) fun n => ((K n).domain i).2⟩

theorem target (i : ι) : 0 ≤ A.y i ∧ A.y i + A.w i ≤ 1 :=
  ⟨ge_of_tendsto' (A.ty i) fun n => ((K n).target i).1,
   le_of_tendsto' ((A.ty i).add (A.tw i)) fun n => ((K n).target i).2⟩

theorem disjoint {i j : ι} (h : i ≠ j) :
    Disjoint (Ioo (A.x i) (A.x i + A.w i)) (Ioo (A.x j) (A.x j + A.w j)) :=
  disjoint_limit (A.tx _) ((A.tx _).add (A.tw _)) (A.tx _) ((A.tx _).add (A.tw _))
    fun n => (K n).disjoint h

theorem disjoint_image {i j : ι} (h : i ≠ j) :
    Disjoint (Ioo (A.y i) (A.y i + A.w i)) (Ioo (A.y j) (A.y j + A.w j)) :=
  disjoint_limit (A.ty _) ((A.ty _).add (A.tw _)) (A.ty _) ((A.ty _).add (A.tw _))
    fun n => (K n).disjoint_image h

def roof (i : ι) := A.area i / A.w i

theorem roof_limit {i : ι} (hi : 0 < A.w i) :
    Tendsto (fun n => R n i) atTop (𝓝 (A.roof i)) := by
  apply ((A.ta i).div (A.tw i) hi.ne').congr'
  exact .of_forall fun n => mul_div_cancel_left₀ _ ((K n).pos i).ne'

theorem roof_ge (hr : ∀ n i, c ≤ R n i) {i : ι} (hi : 0 < A.w i) :
    c ≤ A.roof i := ge_of_tendsto' (A.roof_limit hi) fun n => hr n i

def survivors : Layout {i : ι // 0 < A.w i} where
  x i := A.x i.val
  y i := A.y i.val
  w i := A.w i.val
  pos i := i.property
  sum := by
    rw [← A.sum, ← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < A.w i) A.w]
    have hz (i : {i : ι // ¬ 0 < A.w i}) : A.w i.val = 0 :=
      le_antisymm (le_of_not_gt i.property) (A.nonneg i.val)
    simp only [hz, Finset.sum_const_zero, add_zero]
  domain i := A.domain _
  target i := A.target _
  disjoint := fun _ _ h => A.disjoint (fun e => h (Subtype.ext e))
  disjoint_image := fun _ _ h => A.disjoint_image (fun e => h (Subtype.ext e))

theorem surviving_matches :
    Matches K R A.survivors (fun i => A.roof i.val) Subtype.val :=
  ⟨fun i => A.tx i.val,fun i => A.ty i.val,fun i => A.tw i.val,
    fun i => A.roof_limit i.property⟩

theorem survive (h : ∀ n, Minimal T (K n) (R n))
    (hc : 0 < c) (hr : ∀ n i, c ≤ R n i) (i : ι) : 0 < A.w i := by
  by_contra hi
  have hlt : Fintype.card {j : ι // 0 < A.w j} < Fintype.card ι := by
    apply Fintype.card_lt_of_injective_not_surjective (fun j : {j // 0 < A.w j} => j.val)
      Subtype.val_injective
    intro he
    obtain ⟨j,rfl⟩ := he i
    exact hi j.property
  exact hlt.not_ge ((h 0).least _ ⟨_,_,A.survivors,fun j => A.roof j.val, rfl,
    fun j => hc.trans_le (A.roof_ge hr j.property),
    A.surviving_matches.realized (fun n => (h n).realized)⟩)

def layout (hw : ∀ i, 0 < A.w i) : Layout ι where
  x := A.x
  y := A.y
  w := A.w
  pos := hw
  sum := A.sum
  domain := A.domain
  target := A.target
  disjoint := fun _ _ => A.disjoint
  disjoint_image := fun _ _ => A.disjoint_image

theorem full_matches (hw : ∀ i, 0 < A.w i) : Matches K R (A.layout hw) A.roof id :=
  ⟨A.tx,A.ty,A.tw,fun i => A.roof_limit (hw i)⟩

end Accumulation

end IET.Chart

end
