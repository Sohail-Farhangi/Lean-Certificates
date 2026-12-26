module

public import IET.ExtractionMeasurableSpan

/-! # Ratios of finite-span sections and localization by countable covers -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K E : Type*} [MeasurableSpace X] [Field K] [Field E] [Algebra K E]
    {J : Regular X K} {u v : X → E}

def Ratio (J : Regular X K) (u : X → E) :=
  ∃ a b : X → E, J.Bounded a ∧ J.Bounded b ∧ ∀ x, b x ≠ 0 ∧ a x = b x * u x

theorem Bounded.ratio (hu : J.Bounded u) : J.Ratio u :=
  ⟨u,_,hu,Bounded.const J 1,fun _ => ⟨one_ne_zero,(one_mul _).symm⟩⟩

namespace Ratio

theorem add (hu : J.Ratio u) (hv : J.Ratio v) : J.Ratio (fun x => u x + v x) := by
  obtain ⟨a,b,ha,hb,h₁⟩ := hu
  obtain ⟨c,d,hc,hd,h₂⟩ := hv
  refine ⟨_,_,(ha.mul hd).add (hb.mul hc),hb.mul hd,fun x =>
    ⟨mul_ne_zero (h₁ x).1 (h₂ x).1,?_⟩⟩
  rw [(h₁ x).2,(h₂ x).2]
  ring

theorem mul (hu : J.Ratio u) (hv : J.Ratio v) : J.Ratio (fun x => u x * v x) := by
  obtain ⟨a,b,ha,hb,h₁⟩ := hu
  obtain ⟨c,d,hc,hd,h₂⟩ := hv
  refine ⟨_,_,ha.mul hc,hb.mul hd,fun x => ⟨mul_ne_zero (h₁ x).1 (h₂ x).1,?_⟩⟩
  rw [(h₁ x).2,(h₂ x).2]
  ring

theorem test (hu : J.Ratio u) : MeasurableSet {x | u x = 0} := by
  obtain ⟨a,b,ha,hb,h⟩ := hu
  have he : {x | u x = 0} = {x | a x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,(h x).2,mul_eq_zero,(h x).1,false_or]
  rw [he]
  exact ha.test

theorem inv (hu : J.Ratio u) : J.Ratio (fun x => (u x)⁻¹) := by
  classical
  have h := hu.test
  obtain ⟨a,b,ha,hb,h₁⟩ := hu
  refine ⟨_,_,(Bounded.const J 0).ite hb h,(Bounded.const J 1).ite ha h,fun x => ?_⟩
  by_cases hx : u x = 0
  · simp [hx]
  · simp only [Set.mem_ofPred_eq,ite_eq_right hx,(h₁ x).2]
    exact ⟨mul_ne_zero (h₁ x).1 hx,by rw [mul_assoc,mul_inv_cancel₀ hx,mul_one]⟩

end Ratio

variable {F : Type*} {P : (X → F) → Prop} {a : X → F}

def Local (P : (X → F) → Prop) (a : X → F) :=
  ∃ (g : ℕ → X → F) (t : ℕ → Set X), (∀ n, P (g n)) ∧ (∀ n, MeasurableSet (t n)) ∧
    (∀ x, ∃ n, x ∈ t n) ∧ ∀ n x, x ∈ t n → a x = g n x

theorem localize (ha : P a) : Local P a :=
  ⟨fun _ => a,fun _ => Set.univ,fun _ => ha,fun _ => MeasurableSet.univ,
    fun _ => ⟨0,trivial⟩,fun _ _ _ => rfl⟩

theorem local_of_cover {ι : Type*} [Nonempty ι] [Countable ι]
    (g : ι → X → F) (t : ι → Set X) (hg : ∀ n, P (g n)) (ht : ∀ n, MeasurableSet (t n))
    (hc : ∀ x, ∃ n, x ∈ t n) (he : ∀ n x, x ∈ t n → a x = g n x) : Local P a := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ι
  refine ⟨g ∘ f,t ∘ f,fun n => hg (f n),fun n => ht (f n),fun x => ?_,fun n => he (f n)⟩
  obtain ⟨n,hn⟩ := hc x
  obtain ⟨k,rfl⟩ := hf n
  exact ⟨k,hn⟩

theorem Local.join (ha : Local (Local P) a) : Local P a := by
  obtain ⟨g,t,hg,ht,hc,he⟩ := ha
  unfold Local at hg
  choose f s hf hs hh he' using hg
  apply local_of_cover (fun i : ℕ × ℕ => f i.1 i.2) (fun i => t i.1 ∩ s i.1 i.2)
    (fun _ => hf _ _) (fun _ => (ht _).inter (hs _ _))
  · intro x
    obtain ⟨n,hn⟩ := hc x
    obtain ⟨k,hk⟩ := hh n x
    exact ⟨(n,k),hn,hk⟩
  · rintro ⟨n,k⟩ x ⟨hx,hy⟩
    exact (he n x hx).trans (he' n k x hy)

theorem Local.map {H : Type*} {Q : (X → H) → Prop} (ha : Local P a) (f : F → H)
    (h : ∀ u, P u → Q (fun x => f (u x))) : Local Q (fun x => f (a x)) := by
  obtain ⟨g,t,hg,ht,hc,he⟩ := ha
  exact ⟨fun i x => f (g i x),t,fun i => h _ (hg i),ht,hc,fun i x hx => congrArg f (he i x hx)⟩

theorem Local.map₂ {b : X → F} (ha : Local P a) (hb : Local P b)
    (f : F → F → F) (h : ∀ u v, P u → P v → P (fun x => f (u x) (v x))) :
    Local P (fun x => f (a x) (b x)) := by
  obtain ⟨g,t,hg,ht,hc,he⟩ := ha
  obtain ⟨g',t',hg',ht',hc',he'⟩ := hb
  refine local_of_cover (fun i : ℕ × ℕ => fun x => f (g i.1 x) (g' i.2 x))
    (fun i => t i.1 ∩ t' i.2) (fun i => h _ _ (hg i.1) (hg' i.2))
    (fun _ => (ht _).inter (ht' _)) (fun x => ?_) ?_
  · obtain ⟨n,hn⟩ := hc x
    obtain ⟨m,hm⟩ := hc' x
    exact ⟨(n,m),hn,hm⟩
  · rintro ⟨i,j⟩ x ⟨hi,hj⟩
    exact congrArg₂ f (he i x hi) (he' j x hj)

end IET.Extraction.Regular
end
