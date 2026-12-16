module

public import NilBohr.TriangularEvaluation

/-! # Polynomiality of orbits in triangular coordinates -/

@[expose] public section
noncomputable section

namespace NilBohr.Malcev

open Arithmetic NilSystems.Components Polynomial Filter Function
open scoped Topology

def Scalar (x : ℕ → ℝ) : Prop := ∃ p : ℝ[X], ∀ d : ℕ, x d = p.eval (d : ℝ)

theorem Scalar.const (a : ℝ) : Scalar (fun _ => a) :=
  ⟨C a,fun _ => eval_C.symm⟩

theorem Scalar.add {x y} (hx : Scalar x) (hy : Scalar y) : Scalar (fun d => x d + y d) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨p+q,by intro d; simp only [hp,hq,eval_add]⟩

theorem Scalar.mul {x y} (hx : Scalar x) (hy : Scalar y) : Scalar (fun d => x d * y d) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨p*q,by intro d; simp only [hp,hq,eval_mul]⟩

theorem Scalar.mv {ι : Type} (P : MvPolynomial ι ℝ) (a : ℕ → ι → ℝ)
    (h : ∀ i, Scalar (fun d => a d i)) : Scalar (fun d => MvPolynomial.eval (a d) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using const c
  | add _ _ ih ik => simpa only [map_add] using ih.add ik
  | mul_X _ i ih => simpa only [map_mul,MvPolynomial.eval_X] using ih.mul (h i)

theorem sum_polynomial (p : ℝ[X]) :
    Scalar (fun n => ∑ j ∈ Finset.range n, p.eval (j : ℝ)) := by
  let b := fun i : ℕ => ((fwdDiff (1 : ℝ))^[i]) p.eval 0
  have hz (i : ℕ) (hi : p.natDegree < i) : b i = 0 := by
    exact congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hi (P := p)) 0
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), descPochhammer ℝ (i+1) *
    C ((↑(i+1).factorial : ℝ)⁻¹) * C (b i),fun n => ?_⟩
  have h := sum_range_shift_eq_sum_fwdDiff_iter (1 : ℝ) p.eval 0 n
  simp only [nsmul_eq_mul,mul_one,zero_add] at h
  simp only [h,Polynomial.eval_finsetSum]
  let F := fun i => (n.choose (i+1) : ℝ) * b i
  have e : (∑ i ∈ Finset.range n, F i) = ∑ i ∈ Finset.range (p.natDegree+1), F i := by
    rcases le_total n (p.natDegree+1) with hh|hh
    · apply Finset.sum_subset (Finset.range_mono hh)
      intro i _ hi
      simp only [Finset.mem_range] at hi
      simp only [F,Nat.choose_eq_zero_of_lt (show n < i+1 by omega),Nat.cast_zero,zero_mul]
    · symm
      apply Finset.sum_subset (Finset.range_mono hh)
      intro i _ hi
      simp only [Finset.mem_range] at hi
      simp only [F,hz i (by omega),mul_zero]
  refine e.trans (Finset.sum_congr rfl ?_)
  intro i _
  simp only [F,Nat.cast_choose_eq_descPochhammer_div,eval_mul,eval_C,div_eq_mul_inv]

theorem Scalar.integrate {x : ℕ → ℝ} (h : Scalar (fun d => x (d+1) - x d)) :
    Scalar x := by
  obtain ⟨p,hp⟩ := h
  have hsum := (sum_polynomial p).add (Scalar.const (x 0))
  convert hsum using 1
  funext n
  simp only [← hp,Finset.sum_range_sub, sub_add_cancel]

variable {G : Type} [Group G] {r : ℕ}

abbrev Earlier (i : Fin r) := {j : Fin r // j < i}

def initial (u : Fin r → ℝ) (i : Fin r) : Earlier i → ℝ := fun j => u j.val

/-- A polynomial law for the group product in which the correction to
the sum of the i-th coordinates depends only on preceding coordinates. -/
structure Law (G : Type) [Group G] (r : ℕ) where
  coord : G → Fin r → ℝ
  zero : coord 1 = 0
  P : ∀ i : Fin r, MvPolynomial (Earlier i ⊕ Earlier i) ℝ
  product : ∀ a b : G, ∀ i, coord (a * b) i = coord a i + coord b i +
    MvPolynomial.eval (Sum.elim (initial (coord a) i) (initial (coord b) i)) (P i)

namespace Law

theorem scalar (A : Law G r) {f : ℕ → G} (hf : PolynomialOrbit f) (i : Fin r) :
    Scalar (fun d => A.coord (f d) i) := by
  obtain ⟨k,hk⟩ := hf
  induction k generalizing f i with
  | zero =>
    change ∀ n, f n = 1 at hk
    simp only [hk]
    exact Scalar.const _
  | succ k ih =>
    have hs (j : Fin r) := ih (f := diff f) j (fun n => by rw [← iterate_succ_apply]; exact hk n)
    induction i using WellFoundedLT.induction with
    | ind i hi =>
      have hpoly := Scalar.mv (A.P i) (fun n => Sum.elim (initial (A.coord (diff f n)) i)
        (initial (A.coord (f n)) i)) (by
          rintro (j|j)
          · exact hs j.val
          · exact hi j.val j.property)
      apply Scalar.integrate
      convert (hs i).add hpoly using 1
      funext d
      have he := A.product (diff f d) (f d) i
      rw [show diff f d * f d = f (d+1) by rw [diff,inv_mul_cancel_right]] at he
      rw [he]
      ring

end Law
end NilBohr.Malcev
