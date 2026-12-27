module
public import Revision.Intertwine
public import Revision.Reversal

/-! Lemma 11.3, including the support requirement; no finiteness of the ambient product is needed. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Spin

/-- In fact this works without the finite-support restriction. -/
theorem lemma11_3 {I : Type} (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (c : ∀ i, SU (q i)) (hc : ∀ g, c*g = g*c) {m : ℕ} (hm : 2 ≤ m) (he : c^m = 1) :
    ∃ f : Spin → (∀ i, SU (q i)), Continuous f ∧
      (∀ x, f (rot (root m)*x) = c * f x) ∧ ∀ i, c i = 1 → ∀ x, f x i = 1 := by
  classical
  have : NeZero m := ⟨by omega⟩
  have (i : I) : ∃ f : Spin → SU (q i), Continuous f ∧
      (∀ x, f (rot (root m)*x) = c i * f x) ∧ (c i = 1 → ∀ x, f x = 1) := by
    by_cases h : c i = 1
    · exact ⟨fun _ => 1,continuous_const,by simp [h]⟩
    have : NeZero (q i) := ⟨by have := hq i; omega⟩
    have hi (g : SU (q i)) : c i * g = g * c i := by
      have hu := congrFun (hc (Function.update (1 : ∀ i, SU (q i)) i g)) i
      simpa only [Pi.mul_apply,Function.update_self] using hu
    have ht : (c i)^m = 1 := by simpa using congrFun he i
    obtain ⟨f,hf,hr⟩ := lift_SU hi ht
    exact ⟨f,hf,hr,fun e => (h e).elim⟩
  choose f hf hr hp using this
  exact ⟨fun x i => f i x,continuous_pi hf,fun x => funext fun i => hr i x,hp⟩

theorem lift_pivot (p : ℕ) [NeZero p] :
    ∃ f : Spin → Twin p, Continuous f ∧
      ∀ x, f (rot (root (p*(p+1)))*x) = pivot p * f x := by
  have hp : 0 < p := NeZero.pos p
  have : NeZero (p*(p+1)) := ⟨by positivity⟩
  have hh (q : ℕ) [NeZero q] (h : q ∣ p*(p+1)) :
      ∃ f : Spin → SU q, Continuous f ∧
        ∀ x, f (rot (root (p*(p+1)))*x) = centre q * f x := by
    apply lift_SU (c:=centre q) (fun g => scalar_central _ _ _ g)
    obtain ⟨k,hk⟩ := h
    rw [hk,pow_mul,centre,scalar_pow,one_pow]
  obtain ⟨f,hf,rf⟩ := hh p (dvd_mul_right _ _)
  obtain ⟨g,hg,rg⟩ := hh (p+1) (dvd_mul_left _ _)
  exact ⟨fun x => (f x,g x),hf.prodMk hg,fun x => Prod.ext (rf x) (rg x)⟩

end Katznelson.CentralShift
end
