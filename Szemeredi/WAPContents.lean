module
public import Szemeredi.WAPAlgebra
public import Szemeredi.StateExtension

/-! # Intrinsic means on the weakly almost periodic algebra

The hypothesis on a mean in §2.5 only concerns the weakly almost periodic
algebra. Positive extension to the full bounded-function space is a theorem,
and does not impose any invariance outside that algebra.
-/

@[expose] public section
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace Szemeredi.Amenable

variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S] [Countable S]

def weakAlgebra (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S]
    [Countable S] : Subalgebra ℝ (S →ᵇ ℝ) where
  carrier := {f | WeakWAP f}
  mul_mem' := fun hf hg => (WeakWAP.wap hf |>.mul (WeakWAP.wap hg)).weak_right
  add_mem' := fun hf hg => (WeakWAP.wap hf |>.add (WeakWAP.wap hg)).weak_right
  algebraMap_mem' r := WAP.weak_right ((wapAlgebra S).algebraMap_mem r)
  zero_mem' := (wap_const (S := S) 0).weak_right
  one_mem' := (wap_const (S := S) 1).weak_right

theorem weakAlgebra_eq : weakAlgebra S = wapAlgebra S :=
  SetLike.ext fun _ => weak_iff_double

def leftOnWeak (s : S) (f : weakAlgebra S) : weakAlgebra S :=
  ⟨tr s f.val, ((show WeakWAP f.val from f.prop).wap.left s).weak_right⟩

def rightOnWeak (s : S) (f : weakAlgebra S) : weakAlgebra S :=
  ⟨rightTr s f.val, ((show WeakWAP f.val from f.prop).wap.right s).weak_right⟩

structure WAPMean (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S]
    [Countable S] where
  M : ↥(weakAlgebra S) →ₗ[ℝ] ℝ
  normed : M 1 = 1
  positive : ∀ f : weakAlgebra S, (∀ s, 0 ≤ f.val s) → 0 ≤ M f

namespace WAPMean

def Left (m : WAPMean S) := ∀ s f, m.M (leftOnWeak s f) = m.M f
def Right (m : WAPMean S) := ∀ s f, m.M (rightOnWeak s f) = m.M f
def Invariant (m : WAPMean S) := m.Left ∧ m.Right

/-- Positive extension, with no assumption of invariance. -/
theorem extension (m : WAPMean S) :
    ∃ n : Mean S, ∀ f : weakAlgebra S, n.M f.val = m.M f := by
  let C : PointedCone ℝ (S →ᵇ ℝ) :=
    { carrier := {f | ∀ s, 0 ≤ f s}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun hf hg s => add_nonneg (hf s) (hg s)
      smul_mem' := fun c _ hf s => mul_nonneg c.prop (hf s) }
  let e : (S →ᵇ ℝ) →ₗ.[ℝ] ℝ := ⟨(weakAlgebra S).toSubmodule,m.M⟩
  have hp : ∀ v : e.domain, (v : S →ᵇ ℝ) ∈ C → 0 ≤ e v := m.positive
  have hd : ∀ y : S →ᵇ ℝ, ∃ v : e.domain, (v : S →ᵇ ℝ) + y ∈ C := by
    intro y
    refine ⟨⟨BoundedContinuousFunction.const S ‖y‖,
      (wap_const (S := S) ‖y‖).weak_right⟩, fun s => ?_⟩
    change 0 ≤ ‖y‖ + y s
    have h : |y s| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using y.norm_coe_le_norm s
    linarith [(abs_le.mp h).1]
  obtain ⟨M,hM,hpM⟩ := riesz_extension C e hp hd
  have hm : M 1 = 1 := (hM (1 : weakAlgebra S)).trans m.normed
  have hmono : ∀ f g : S →ᵇ ℝ, (∀ x, f x ≤ g x) → M f ≤ M g := by
    intro f g h
    exact sub_nonneg.mp ((map_sub M g f) ▸ hpM (g-f) (fun x => sub_nonneg.mpr (h x)))
  exact ⟨⟨M,hm,hmono⟩,hM⟩

theorem extend_invariant {m : WAPMean S} (hm : m.Invariant) :
    ∃ n : Mean S, WAPInvariant n ∧ ∀ f : weakAlgebra S, n.M f.val = m.M f := by
  obtain ⟨n,hn⟩ := m.extension
  refine ⟨n,?_,hn⟩
  intro f hf s
  let w : weakAlgebra S := ⟨f,hf.weak_right⟩
  exact ⟨(hn (leftOnWeak s w)).trans ((hm.1 s w).trans (hn w).symm),
    (hn (rightOnWeak s w)).trans ((hm.2 s w).trans (hn w).symm)⟩

def lower (m : WAPMean S) (B : Set S) :=
  sSup {r | ∃ f : weakAlgebra S, (∀ x, f.val x ≤ ind B x) ∧ m.M f = r}

def upper (m : WAPMean S) (B : Set S) :=
  sInf {r | ∃ f : weakAlgebra S, (∀ x, ind B x ≤ f.val x) ∧ m.M f = r}

variable {m : WAPMean S} {n : Mean S}

theorem lower_eq (hn : ∀ f : weakAlgebra S, n.M f.val = m.M f) (B : Set S) :
    m.lower B = lowerWAP n B := by
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_, WeakWAP.wap f.prop,hf,hn f⟩
  · rintro ⟨f,hf,hb,rfl⟩
    exact ⟨⟨f,hf.weak_right⟩,hb,(hn ⟨f,hf.weak_right⟩).symm⟩

theorem upper_eq (hn : ∀ f : weakAlgebra S, n.M f.val = m.M f) (B : Set S) :
    m.upper B = upperWAP n B := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_, WeakWAP.wap f.prop,hf,hn f⟩
  · rintro ⟨f,hf,hb,rfl⟩
    exact ⟨⟨f,hf.weak_right⟩,hb,(hn ⟨f,hf.weak_right⟩).symm⟩

/-- Proposition 2.10 with an intrinsic invariant mean. -/
theorem bounds (hm : m.Invariant) (B : Set S) :
    0 ≤ m.lower B ∧ m.lower B ≤ dmp B ∧ dmp B ≤ m.upper B ∧ m.upper B ≤ 1 := by
  obtain ⟨p,hp,h⟩ := extend_invariant hm
  rw [lower_eq h,upper_eq h]
  obtain ⟨l,u⟩ := wap_bounds p hp B
  exact ⟨lowerWAP_nonneg p hp B,l,u,upperWAP_le_one p hp B⟩

theorem indicator (hm : m.Invariant) {B : Set S} (hB : WeakWAP (ind B)) :
    dmp B = m.M ⟨ind B,hB⟩ := by
  obtain ⟨p,hp,h⟩ := extend_invariant hm
  exact (wap_indicator p hp B hB.wap).trans (h ⟨_,hB⟩)

theorem complement (hm : m.Invariant) (B : Set S) : m.upper B = 1 - m.lower Bᶜ := by
  obtain ⟨p,hp,h⟩ := extend_invariant hm
  rw [upper_eq h,lower_eq h]
  apply le_antisymm
  · apply le_sub_comm.mp
    refine csSup_le ⟨_,_,wap_const 0,ind_nonneg _,rfl⟩ ?_
    rintro _ ⟨f,hf,hb,rfl⟩
    apply le_sub_comm.mpr
    have hcomp : ∀ x, ind B x ≤ (1 - f) x := by
      intro x
      have hh := hb x
      by_cases hx : x ∈ B <;> simp [ind_apply,hx] at hh ⊢ <;> linarith
    refine csInf_le ⟨dmp B,?_⟩ ⟨_,wap_compl hf,hcomp,by rw [map_sub,p.normed]⟩
    rintro _ ⟨g,hg,hb,rfl⟩
    exact majorant p hp hg B hb
  · refine le_csInf ⟨_,_,wap_const 1,ind_le_one _,rfl⟩ ?_
    rintro _ ⟨f,hf,hb,rfl⟩
    apply sub_le_comm.mp
    have hcomp : ∀ x, (1 - f) x ≤ ind Bᶜ x := by
      intro x
      have hh := hb x
      by_cases hx : x ∈ B <;> simp [ind_apply,hx] at hh ⊢ <;> linarith
    refine le_csSup ⟨dmp Bᶜ,?_⟩ ⟨_,wap_compl hf,hcomp,by rw [map_sub,p.normed]⟩
    rintro _ ⟨g,hg,hb,rfl⟩
    exact minorant g p hp hg Bᶜ hb

end WAPMean
end Szemeredi.Amenable
