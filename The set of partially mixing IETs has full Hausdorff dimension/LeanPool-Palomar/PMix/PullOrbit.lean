module

public import PMix.BladeAction
public import PMix.PrefixDrift

/-! # Pullback permutations of a finite family of planes -/
@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix
namespace PMix.Wedge
variable {k : ℕ} {M N : Square k} {s : Set (Submodule ℝ (Blade k))}
    {V : Submodule ℝ (Blade k)}

def Permutes (s : Set (Submodule ℝ (Blade k))) (M : Square k) :=
  IsUnit M ∧ MapsTo (pull M) s s

theorem Permutes.one (s : Set (Submodule ℝ (Blade k))) : Permutes s 1 :=
  ⟨isUnit_one,fun W h ↦ by rwa [pull_one]⟩

theorem Permutes.mul (h : Permutes s M) (g : Permutes s N) : Permutes s (M*N) :=
  ⟨h.1.mul g.1,fun _ hw ↦ by rw [pull_mul]; exact h.2 (g.2 hw)⟩

theorem Permutes.pow (h : Permutes s M) (n : ℕ) : Permutes s (M^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem pull_cancel (h : IsUnit M) (V : Submodule ℝ (Blade k)) :
    pull M⁻¹ (pull M V) = V := by
  rw [← pull_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h),pull_one]

theorem Permutes.period (h : Permutes s M) (hs : s.Finite) (hv : V ∈ s) :
    ∃ n : ℕ, 0 < n ∧ pull (M^n) V = V := by
  have hf : MapsTo (fun n : ℕ ↦ pull (M^n) V) univ s :=
    fun n _ ↦ (h.pow n).2 hv
  obtain ⟨a,_,b,_,hn,he⟩ := infinite_univ.exists_ne_map_eq_of_mapsTo hf hs
  suffices hp : ∀ i j : ℕ, i < j → pull (M^i) V = pull (M^j) V →
      ∃ n : ℕ, 0 < n ∧ pull (M^n) V = V by
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact hp a b hl he
    · exact hp b a hl he.symm
  intro i j hij hh
  refine ⟨j-i,by omega,?_⟩
  have he' : M^j = M^i * M^(j-i) := by rw [← pow_add,Nat.add_sub_of_le hij.le]
  rw [he',pull_mul] at hh
  exact ((show Function.LeftInverse (pull (M^i)⁻¹) (pull (M^i)) from
    pull_cancel (h.pow i).1).injective hh).symm

theorem Permutes.inverse (h : Permutes s M) (hs : s.Finite) : Permutes s M⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h.1
  refine ⟨⟨⟨M⁻¹,M,Matrix.nonsing_inv_mul _ hd,Matrix.mul_nonsing_inv _ hd⟩,rfl⟩,?_⟩
  intro V hv
  obtain ⟨n,hn,he⟩ := h.period hs hv
  cases n with
  | zero => omega
  | succ n =>
    rw [pow_succ',pull_mul] at he
    have hh := congrArg (pull M⁻¹) he
    rw [pull_cancel h.1] at hh
    rw [← hh]
    exact (h.pow n).2 hv

theorem Permutes.words {ι : Type*} {A : ι → Square k}
    (h : ∀ i, Permutes s (A i)) (l : List ι) : Permutes s (multiply A l) := by
  induction l with
  | nil => exact one _
  | cons i l ih => exact (h i).mul ih

end PMix.Wedge
