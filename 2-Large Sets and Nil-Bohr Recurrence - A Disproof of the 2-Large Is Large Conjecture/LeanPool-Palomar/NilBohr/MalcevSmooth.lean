module

public import NilBohr.MalcevParameters
public import NilBohr.Leibman
public import NilBohr.NilSystems

/-! # Smoothness of continuous polynomial maps to the real line

Taking a discrete primitive along a line gives an ordinary polynomial
in its parameter, with smooth coefficients in the base point, for the
increment of the function.  Comparing two integer grids and using
continuity extends this formula to all real parameters.  We add the
increments along a basis to recover the original function.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open Polynomial Multiplicative
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

inductive SmoothParam : (E → ℝ → ℝ) → Prop where
  | term (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (p : ℝ[X]) :
      SmoothParam (fun x t => f x * p.eval t)
  | add {f g} (hf : SmoothParam f) (hg : SmoothParam g) :
      SmoothParam (fun x t => f x t + g x t)

namespace SmoothParam

variable {f : E → ℝ → ℝ}

theorem primitive (h : SmoothParam f) :
    ∃ g, SmoothParam g ∧ (∀ x, g x 0 = 0) ∧ ∀ x t, g x (t+1) - g x t = f x t := by
  induction h with
  | term u hu p =>
    obtain ⟨q,h0,hq⟩ := antidifference p
    exact ⟨_,term u hu q,by simp [h0],by intro x t; simp only [← mul_sub,hq]⟩
  | add _ _ ih ik =>
    obtain ⟨u,hu,h0,h1⟩ := ih
    obtain ⟨v,hv,k0,k1⟩ := ik
    exact ⟨_,hu.add hv,by simp [h0,k0],fun x t => by rw [add_sub_add_comm,h1,k1]⟩

theorem slice (h : SmoothParam f) (x : E) : ∃ p : ℝ[X], ∀ t, f x t = p.eval t := by
  induction h with
  | term u hu p => exact ⟨C (u x) * p, by simp⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨p+q,by simp [hp,hq]⟩

theorem smooth (h : SmoothParam f) : ContDiff ℝ ∞ (fun z : E × ℝ => f z.1 z.2) := by
  induction h with
  | term u hu p =>
    apply (hu.comp contDiff_fst).mul
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial i c =>
      simp only [eval_monomial]
      exact contDiff_const.mul (contDiff_snd.pow i)
  | add _ _ ih ik => exact ih.add ik

theorem constant {g : E → ℝ} (h : ContDiff ℝ ∞ g) :
    SmoothParam (fun x _ => g x) := by
  simpa only [eval_one,mul_one] using term g h 1

/-- Extend polynomial identities from all integral grids to every real line. -/
theorem grid {F : E → ℝ} (hc : Continuous F)
    (hint : ∀ v : E, ∃ Q, SmoothParam Q ∧
      ∀ (x : E) (z : ℤ), F (x+(z:ℝ) • v) - F x = Q x z) (v : E) :
    SmoothParam (fun x t => F (x+t • v) - F x) := by
  obtain ⟨Q,hQ,hq⟩ := hint v
  suffices (fun x t => F (x+t • v) - F x) = Q by rw [this]; exact hQ
  funext x
  obtain ⟨p,hp⟩ := hQ.slice x
  rw [show Q x = fun t => p.eval t from funext hp]
  apply Rat.denseRange_cast.equalizer _ p.continuous
  · funext q
    let d : ℝ := q.den
    have hd : d ≠ 0 := by unfold d; exact_mod_cast q.den_ne_zero
    obtain ⟨U,hU,hu⟩ := hint (d⁻¹ • v)
    obtain ⟨r,hr⟩ := hU.slice x
    have eq : p = r.comp (C d * X) := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (Int.cast_injective (α := ℝ))).mono
      rintro _ ⟨z,rfl⟩
      simp only [Set.mem_ofPred_eq,eval_comp,eval_mul,eval_C,eval_X,← hp,← hr,← hq]
      have hz := hu x ((q.den : ℤ) * z)
      rw [Int.cast_mul, Int.cast_natCast, smul_smul,
        show (q.den : ℝ) * z * d⁻¹ = z by change d * z * d⁻¹ = _; field_simp] at hz
      exact hz
    change F (x+(q:ℝ) • v) - F x = p.eval (q:ℝ)
    rw [eq,eval_comp,eval_mul,eval_C,eval_X,← hr,Rat.cast_def,
      show d * ((q.num : ℝ) / q.den) = q.num by change d * (_ / d) = _; field_simp,
      ← hu, smul_smul, div_eq_mul_inv]
  · exact (hc.comp (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const

end SmoothParam


variable [FiniteDimensional ℝ E]

theorem smooth_of_increments {F : E → ℝ}
    (h : ∀ v : E, SmoothParam (fun x t => F (x+t • v) - F x)) :
    ContDiff ℝ ∞ F := by
  let b := Module.finBasis ℝ E
  let L : Fin (Module.finrank ℝ E) → E →ₗ[ℝ] E := fun i => (b.coord i).smulRight (b i)
  have hs (s : Finset (Fin (Module.finrank ℝ E))) :
      ContDiff ℝ ∞ (fun x => F ((∑ i ∈ s, L i) x)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,LinearMap.zero_apply]
      exact contDiff_const
    | @insert i s hi ih =>
      have h1 : ContDiff ℝ ∞ (fun x => (∑ j ∈ s, L j) x) :=
        (∑ j ∈ s, L j).toContinuousLinearMap.contDiff
      have h2 : ContDiff ℝ ∞ (fun x => (b.coord i) x) :=
        (b.coord i).toContinuousLinearMap.contDiff
      have ht := ((h (b i)).smooth.comp (h1.prodMk h2)).add ih
      rw [Finset.sum_insert hi, add_comm]
      simpa only [Function.comp_apply, sub_add_cancel, LinearMap.add_apply, L,
        LinearMap.smulRight_apply] using ht
  simpa only [L,LinearMap.sum_apply,LinearMap.smulRight_apply,Module.Basis.coord_apply,
    Module.Basis.sum_repr] using hs Finset.univ

theorem Vanish.smooth_lines {f : E → Multiplicative ℝ} {k : ℕ} (h : Vanish k f)
    (hc : Continuous f) :
    (ContDiff ℝ ∞ (fun x => (f x).toAdd)) ∧
    ∀ v : E, SmoothParam (fun x t => (f (x + t • v)).toAdd) := by
  induction k generalizing f with
  | zero =>
    change ∀ x, f x = 1 at h
    simp only [h,toAdd_one]
    exact ⟨contDiff_const,fun _ => SmoothParam.constant contDiff_const⟩
  | succ k ih =>
    let F := fun x => (f x).toAdd
    have hint (v : E) : ∃ Q, SmoothParam Q ∧
        ∀ (x : E) (z : ℤ), F (x+(z:ℝ) • v) - F x = Q x z := by
      have hD : Continuous (D v f) :=
        (hc.comp (continuous_id.add continuous_const)).mul hc.inv
      obtain ⟨Q,hQ,hz,hq⟩ := ((ih (h v) hD).2 v).primitive
      refine ⟨Q,hQ,?_⟩
      intro x z
      have he (y : ℤ) : Q x ↑(y+1) - Q x y =
          F (x+((y+1:ℤ):ℝ) • v) - F (x+(y:ℝ) • v) := by
        simp only [Int.cast_add,Int.cast_one,add_smul,one_smul,← add_assoc,hq,D,
          toAdd_mul,toAdd_inv,F,sub_eq_add_neg]
      induction z with
      | zero => simp [hz]
      | succ n ht => linarith [he n]
      | pred n ht =>
        have hy := he (-(n : ℤ) - 1)
        rw [sub_add_cancel] at hy
        linarith
    have hp := SmoothParam.grid (F := F) (continuous_toAdd.comp hc) hint
    have hs := smooth_of_increments hp
    exact ⟨hs,fun v => by
      simpa only [sub_add_cancel,F] using (hp v).add (SmoothParam.constant hs)⟩

theorem Poly.smooth {f : E → Multiplicative ℝ} (hf : Poly f) (hc : Continuous f) :
    ContDiff ℝ ∞ (fun x => (f x).toAdd) := by
  obtain ⟨_,h⟩ := hf
  exact (h.smooth_lines hc).1

end NilBohr.Malcev
