module

public import NilBohr.ComponentsIncrements
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Averaging bounded increments in a nilpotent group

We work in the compact set of normalized functions with prescribed
increment bounds. Averaging along h preserves the additivity laws
already imposed and adds the law for h. Compactness passes from finite
families of elements of Zₖ₊₁ to the entire next central level.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.Increments

open Subgroup Filter Set
open scoped Topology

variable {G : Type} [Group G]

def Good (B : G → ℝ) (Γ : Subgroup G) (p : Γ → ℝ) (A : Set G) : Set (G → ℝ) :=
  {F | Bound F B ∧ F 1 = 0 ∧ (∀ a : Γ, ∀ x, F (x*a.val) = F x + p a) ∧
    ∀ a ∈ A, Stable F a}

variable {B F : G → ℝ} {Γ : Subgroup G} {p : Γ → ℝ} {A : Set G}

private theorem closed_all {X : Type} {ι : Sort*} [TopologicalSpace X] {P : X → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

theorem closed_stable (a : G) : IsClosed {F : G → ℝ | Stable F a} :=
  closed_all fun x => isClosed_eq (continuous_apply (x*a))
    ((continuous_apply x).add (continuous_apply a))

theorem compact_good (B : G → ℝ) (Γ : Subgroup G) (p : Γ → ℝ) (A : Set G) :
    IsCompact (Good B Γ p A) := by
  have hb : IsClosed {F : G → ℝ | Bound F B} :=
    closed_all fun x => closed_all fun y => isClosed_le
      (((continuous_apply (x*y)).sub (continuous_apply y)).abs) continuous_const
  have hc : IsClosed (Good B Γ p A) :=
    hb.inter ((isClosed_eq (continuous_apply 1) continuous_const).inter
      ((closed_all fun a => closed_all fun x => isClosed_eq (continuous_apply (x*a.val))
        ((continuous_apply x).add continuous_const)).inter
        (closed_all fun a => closed_all fun _ => closed_stable a)))
  apply (isCompact_pi_infinite (fun x => isCompact_Icc (a := -(B x)) (b := B x))).of_isClosed_subset hc
  intro F hF x
  have hx := hF.1 x 1
  rw [mul_one,hF.2.1,sub_zero] at hx
  exact abs_le.mp hx

def delta (F : G → ℝ) (h : G) (i : ℕ) (x : G) := F (x * h^i) - F (h^i)

def mean (F : G → ℝ) (h : G) (n : ℕ) (x : G) :=
  (∑ i ∈ Finset.range n, delta F h i x) / n

theorem bound_mean (hb : Bound F B) (h : G) {n : ℕ} (hn : 0 < n) :
    Bound (mean F h n) B := by
  intro x y
  have hpos : (0:ℝ) < n := by positivity
  rw [mean,mean,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hpos,
    div_le_iff₀ hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range n, B x := by
      apply Finset.sum_le_sum
      intro i _
      rw [delta,delta,sub_sub_sub_cancel_right,mul_assoc]
      exact hb _ _
    _ = B x * n := by simp [mul_comm]

theorem mean_delta (F : G → ℝ) (h x : G) (n : ℕ) :
    mean F h n (x*h) - mean F h n h - mean F h n x =
      (delta F h n x - delta F h 0 x) / n := by
  unfold mean
  rw [← sub_div,← sub_div,← Finset.sum_sub_distrib]
  have hd (i : ℕ) : delta F h i (x*h) - delta F h i h = delta F h (i+1) x := by
    unfold delta
    rw [pow_succ',mul_assoc,sub_sub_sub_cancel_right]
  simp_rw [hd]
  have he := (Finset.sum_range_succ (fun i => delta F h i x) n).symm.trans
    (Finset.sum_range_succ' (fun i => delta F h i x) n)
  congr 1
  linarith

theorem tendsto_delta (hb : Bound F B) (h x : G) :
    Tendsto (fun n => mean F h n (x*h) - mean F h n h - mean F h n x) atTop (𝓝 0) := by
  simp_rw [mean_delta]
  have hl := tendsto_const_div_atTop_nhds_zero_nat (-(2*B x))
  have hu := tendsto_const_div_atTop_nhds_zero_nat (2*B x)
  have he (n : ℕ) : |delta F h n x - delta F h 0 x| ≤ 2*B x := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb x _) (hb x _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => div_le_div_of_nonneg_right (abs_le.mp (he n)).1 (by positivity))
    (fun n => div_le_div_of_nonneg_right (abs_le.mp (he n)).2 (by positivity))

variable [Group.IsNilpotent G]

theorem mean_stable (hb : Bound F B) {k : ℕ} (hz : ∀ b ∈ Z G k, Stable F b)
    {h : G} (hh : h ∈ Z G (k+1)) {a : G} (ha : Stable F a)
    {n : ℕ} (hn : 0 < n) (x : G) :
    mean F h n (x*a) = mean F h n x + F a := by
  have hd (i : ℕ) : delta F h i (x*a) = delta F h i x + F a := by
    unfold delta
    rw [shift_value hb hz ((Z G _).pow_mem hh i) ha x]
    ring
  unfold mean
  simp_rw [hd,Finset.sum_add_distrib,add_div]
  have hne : (n:ℝ) ≠ 0 := by positivity
  simp [hne]

theorem mean_good (hf : F ∈ Good B Γ p A) {k : ℕ} (hz : (Z G k : Set G) ⊆ A)
    {h : G} (hh : h ∈ Z G (k+1)) {n : ℕ} (hn : 0 < n) :
    mean F h n ∈ Good B Γ p A := by
  have hfix : ∀ b ∈ Z G k, Stable F b := fun b hb => hf.2.2.2 b (hz hb)
  have hzero : mean F h n 1 = 0 := by simp [mean,delta]
  refine ⟨bound_mean hf.1 h hn,hzero,?_,?_⟩
  · intro a x
    have he : F a.val = p a := by simpa [hf.2.1] using hf.2.2.1 a 1
    have hs : Stable F a.val := by intro y; rw [he,hf.2.2.1 a]
    rw [mean_stable hf.1 hfix hh hs hn x,he]
  · intro a ha x
    have he := mean_stable hf.1 hfix hh (hf.2.2.2 a ha) hn
    have hval := he 1
    rw [one_mul,hzero,zero_add] at hval
    rw [he,hval]

theorem add_one (hf : F ∈ Good B Γ p A) {k : ℕ} (hz : (Z G k : Set G) ⊆ A)
    {h : G} (hh : h ∈ Z G (k+1)) :
    (Good B Γ p (insert h A)).Nonempty := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have he : ∀ᶠ n in (L : Filter ℕ), mean F h n ∈ Good B Γ p A :=
    ((eventually_gt_atTop 0).filter_mono hL).mono fun _ hn => mean_good hf hz hh hn
  obtain ⟨f,hf',ht⟩ := (compact_good B Γ p A).ultrafilter_le_nhds'
    (L.map (mean F h)) he
  have hc : Tendsto (mean F h) L (𝓝 f) := ht
  have ha := tendsto_pi_nhds.mp hc
  refine ⟨f,hf'.1,hf'.2.1,hf'.2.2.1,?_⟩
  intro a ha'
  rcases ha' with rfl|ha'
  · intro x
    have hl := tendsto_nhds_unique (((ha (x*a)).sub (ha a)).sub (ha x))
      ((tendsto_delta hf.1 a x).mono_left hL)
    linarith
  · exact hf'.2.2.2 _ ha'

theorem add_level {k : ℕ} (hf : (Good B Γ p (Z G k)).Nonempty) :
    (Good B Γ p (Z G (k+1))).Nonempty := by
  classical
  let H := Z G (k+1)
  have hfin (s : Finset H) :
      (Good B Γ p ((Z G k : Set G) ∪ (Subtype.val '' (s : Set H)))).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | @insert h s _ ih =>
      rw [Finset.coe_insert,image_insert_eq,union_insert]
      obtain ⟨f,hf⟩ := ih
      exact add_one hf subset_union_left h.property
  obtain ⟨f,hf',hs⟩ := (compact_good B Γ p (Z G k)).inter_iInter_nonempty
    (fun a : H => {f | Stable f a.val}) (fun a => closed_stable _) (by
      intro s
      obtain ⟨f,hb,h1,hp,ha⟩ := hfin s
      refine ⟨f,⟨hb,h1,hp,fun a h => ha a (Or.inl h)⟩,?_⟩
      exact mem_iInter₂.mpr fun a h => ha _ (Or.inr ⟨a,h,rfl⟩))
  exact ⟨f,hf'.1,hf'.2.1,hf'.2.2.1,fun a h => mem_iInter.mp hs (⟨a,h⟩ : H)⟩

theorem additive (hf : Bound F B) (h1 : F 1 = 0)
    (hp : ∀ a : Γ, ∀ x, F (x*a.val) = F x + p a) :
    ∃ f : G → ℝ, (∀ x, |f x| ≤ B x) ∧ (∀ x y, f (x*y) = f x + f y) ∧ ∀ a : Γ, f a.val = p a := by
  have h (k : ℕ) : (Good B Γ p (Z G k)).Nonempty := by
    induction k with
    | zero =>
      refine ⟨F,hf,h1,hp,?_⟩
      intro a ha x
      rw [show a = 1 from mem_bot.mp ha,mul_one,h1,add_zero]
    | succ _ ih => exact add_level ih
  obtain ⟨k,hk⟩ := Group.IsNilpotent.nilpotent G
  obtain ⟨f,hb,h0,hval,ha⟩ := h k
  refine ⟨f,?_,fun x y => ha y (by simp [Z,hk]) x,?_⟩
  · intro x
    simpa [h0] using hb x 1
  · intro a
    simpa [h0] using hval a 1

end NilBohr.NilSystems.Components.Increments
