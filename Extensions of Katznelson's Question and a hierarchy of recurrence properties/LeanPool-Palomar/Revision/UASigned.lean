module
public import Revision.UANewton
public import Revision.UAExtend
public import Revision.UCFlag

/-! Newton expansion evaluated on a line of the lattice, including negative parameters. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Jets

variable {A : Register} {J : Type}

theorem by_differences (f g : ℤ → ℝ) (h : f 0 = g 0)
    (he : ∀ n, f (n+1)-f n = g (n+1)-g n) (d : ℤ) : f d = g d := by
  induction d using Int.induction_on with
  | zero => exact h
  | succ i hi => linarith [he i]
  | pred i hi =>
    have hh := he (-(i:ℤ)-1)
    rw [sub_add_cancel] at hh
    linarith

theorem line {ψ : M A J →ₗ[ℝ] ℝ} {m : ℕ} {b : M A J}
    (h : Kills ψ m b) (a : A.Row) (d : ℤ) :
    ψ (z (d • a) • b) =
      ∑ i ∈ range m, coeff i d * ψ ((z a - 1)^i • b) := by
  induction m generalizing b d with
  | zero =>
    rw [Finset.sum_range_zero]
    exact h _ (by rw [pow_zero,Ideal.one_eq_top]; trivial)
  | succ m ih =>
    let v := fun i : ℕ => ψ ((z a - 1)^i • b)
    refine by_differences (fun n => ψ (z (n • a) • b))
      (fun n => ∑ i ∈ range (m+1), coeff i n * v i) ?_ ?_ d
    · simp [Finset.sum_range_succ',at_zero,v,z_zero,show coeff 0 0 = 1 from rfl]
    intro n
    rw [Int.cast_add,Int.cast_one,identity_shift (m:=m) v,add_sub_cancel_left]
    rw [add_smul,one_smul,z_add,mul_smul,← map_sub,← smul_sub,
      show z a • b - b = (z a - 1) • b by rw [sub_smul,one_smul],
      ih (h.drop a)]
    exact Finset.sum_congr rfl fun i _ => by rw [show v (i+1) =
      ψ ((z a-1)^i • ((z a-1) • b)) by unfold v; rw [pow_succ,mul_smul]]




inductive Track : (ℤ → A.Row) → Prop
| zero : Track (fun _ => 0)
| append {u : ℤ → A.Row} {f : ℤ → ℤ} (a : A.Row) (hu : Track u)
    (hf : IntegralCentered f) : Track (fun t => f t • a + u t)

theorem times_offset {f g : ℤ → ℝ} {c : ℝ}
    (hf : Centered f) (hg : Centered (fun t => g t-c)) :
    Centered (fun t => f t*g t) := by
  convert (hf.mul hg).add (Centered.scale c hf) using 1
  ext t
  ring

theorem along {ψ : M A J →ₗ[ℝ] ℝ} {m : ℕ}
    (h : ∀ b, Kills ψ (m+1) b)
    {u : ℤ → A.Row} (hu : Track u) (b : M A J) :
    Centered (fun t => ψ (z (u t) • b) - ψ b) := by
  induction hu generalizing b with
  | zero => simp only [z_zero,one_smul,sub_self]; exact .zero
  | @append u f a _ hf ih =>
    let v := fun i => (z a-1)^(i+1:ℕ) • b
    let w := fun (i : ℕ) (t : ℤ) => coeff (i+1) (f t) * ψ (z (u t) • v i)
    have hw : Centered (fun t => ∑ i ∈ range m, w i t) :=
      Register.centerSum _ w fun i => times_offset (coeff_phase hf i) (ih (v i))
    convert hw.add (ih b) using 1
    ext t
    rw [z_add,mul_smul,line (h _),Finset.sum_range_succ']
    simp only [show ∀ x, coeff 0 x = 1 from fun _ => rfl,pow_zero,one_smul,one_mul,
      add_sub_assoc,w,v]
    congr 2
    funext i
    rw [smul_comm]



open Katznelson.Lifting.RegisterAction.Congruences
open scoped Classical

theorem concat {u v : ℤ → A.Row} (hu : Track u) (hv : Track v) :
    Track (fun t => u t + v t) := by
  induction hu with
  | zero => simpa using hv
  | append a _ hf ih =>
    simp only [add_assoc]
    exact .append _ ih hf

theorem concat_sum (S : Finset J) (u : J → ℤ → A.Row) (hu : ∀ j, Track (u j)) :
    Track (fun t => ∑ j ∈ S, u j t) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | insert j S hj ih => simp only [sum_insert hj]; exact concat (hu j) ih

theorem track_of {u : ℤ → A.Row} (h : ∀ i j, IntegralCentered (fun t => u t i j)) :
    Track u := by
  have he : u = fun t => ∑ i, ∑ j, (u t i j) • cell A i j :=
    funext fun _ => cells A _
  rw [he]
  apply concat_sum Finset.univ (fun i t => ∑ j, (u t i j) • cell A i j)
  intro i
  apply concat_sum Finset.univ (fun j t => (u t i j) • cell A i j)
  intro j
  simpa only [add_zero] using Track.append (cell A i j) .zero (h i j)

theorem matrix_track (A : Register) (r : A.Row) :
    Track (fun t => A.move t r-r) := by
  apply track_of
  intro i j
  have hh := Register.centerSum Finset.univ
    (fun k t => (r k j : ℝ) * A.col i t k) (fun k => A.col_phase i k _)
  unfold IntegralCentered
  convert hh using 1
  ext t
  simp [Register.col,mul_sub,mul_ite,Finset.sum_sub_distrib]


end Jets

end Katznelson.Expressions
end
