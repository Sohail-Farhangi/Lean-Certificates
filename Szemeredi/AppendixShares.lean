module

public import Szemeredi.AppendixMass

/-!
# Sharing finite seeds among vertices

A seed contributes one group-valued slot at each vertex whose own row
does not observe the seed. Its code is the sum of those slots plus a
uniform offset. Deleting vertex i retains precisely the visible seeds of
row i, while refreshing all hidden slots independently. The independent
offsets also handle seeds observed by every row.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace Szemeredi.Simplex

variable {J V : Type*} {C : J → Type*} {k : ℕ}

def LocalRows (S : Fin (k+1) → Set J) (P : Fin (k+1) → (∀ j, C j) → Prop) : Prop :=
  ∀ i z y, (∀ j ∈ S i, z j = y j) → (P i z ↔ P i y)

def success (P : Fin (k+1) → (∀ j, C j) → Prop) (z : ∀ j, C j) :=
  flag (∀ i, P i z)

section Code

variable [AddCommGroup V] (S : Fin (k+1) → Set J)

def shares (x : Fin (k+1) → J → V) (j : J) : V := by
  classical
  exact ∑ i, if j ∈ S i then 0 else x i j

def code (f : ∀ j, V → C j) (z : J → V) (x : Fin (k+1) → J → V) (j : J) :=
  f j (z j + shares S x j)

theorem shares_add (x : Fin (k+1) → J → V) (i : Fin (k+1)) (u : J → V)
    (j : J) [Decidable (j ∈ S i)] :
    shares S (Function.update x i (x i + u)) j =
      shares S x j + if j ∈ S i then 0 else u j := by
  classical
  unfold shares
  let c := if j ∈ S i then (0 : V) else u j
  conv_rhs => rhs; change c; rw [← Fintype.sum_ite_eq i (fun _ => c)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : i = a
  · subst a
    by_cases hj : j ∈ S i <;> simp [c,hj]
  simp [Function.update_of_ne (Ne.symm h),h]

theorem code_add (f : ∀ j, V → C j) (z : J → V) (x : Fin (k+1) → J → V)
    (i : Fin (k+1)) [DecidablePred (· ∈ S i)] (u : J → V) :
    code S f z (Function.update x i (x i + u)) = fun j =>
      if j ∈ S i then code S f z x j else f j ((z + shares S x + u) j) := by
  funext j
  unfold code
  rw [shares_add]
  by_cases hj : j ∈ S i <;> simp [hj,add_assoc]

theorem code_local (f : ∀ j, V → C j) (z : J → V)
    {P : Fin (k+1) → (∀ j, C j) → Prop} (hp : LocalRows S P)
    (i : Fin (k+1)) (x : Fin (k+1) → J → V) (u : J → V) :
    P i (code S f z (Function.update x i u)) ↔ P i (code S f z x) := by
  classical
  apply hp
  intro j hj
  have h := congrFun (code_add S f z x i (u-x i)) j
  simpa [hj] using h

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (C j)] [Fintype V]

theorem code_fiber (f : ∀ j, V → C j) (z : J → V) (w : (∀ j, C j) → ℝ)
    (i : Fin (k+1)) (x : Fin (k+1) → J → V) :
    (𝔼 u, w (code S f z (Function.update x i u))) =
      mass (freeze (fun j => frequency (f j)) (S i) (code S f z x)) w := by
  classical
  rw [← frozen_eval]
  refine Eq.trans (b := 𝔼 u, w (code S f z (Function.update x i (x i + u))))
    (Fintype.expect_equiv (Equiv.addLeft (x i)) _ _ (fun _ => rfl)).symm ?_
  apply Fintype.expect_equiv (Equiv.addLeft (z + shares S x))
  intro u
  exact congrArg w (code_add S f z x i u)

theorem code_average (f : ∀ j, V → C j) (w : (∀ j, C j) → ℝ) :
    (𝔼 z : J → V, 𝔼 x, w (code S f z x)) = mass (fun j => frequency (f j)) w := by
  rw [Finset.expect_comm,← frequency_eval]
  refine Eq.trans ?_ (Fintype.expect_const (ι := Fin (k+1) → J → V) _)
  exact Finset.expect_congr rfl fun x _ =>
    Fintype.expect_equiv (Equiv.addRight (shares S x)) _ _ fun _ => rfl

theorem share_line {a b r : ℝ} (ha : 0 ≤ a) (hl : ∀ H : Graph k, a*d H+b ≤ t H)
    (f : ∀ j, V → C j) {P : Fin (k+1) → (∀ j, C j) → Prop} (hp : LocalRows S P)
    (w : (∀ j, C j) → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : ∀ z, ¬ (∀ i, P i z) → w z = 0)
    (hr : 0 < r)
    (hc : ∀ i z, mass (freeze (fun j => frequency (f j)) (S i) z) w ≤ r) :
    a * (mass (fun j => frequency (f j)) w / r) + b ≤
      mass (fun j => frequency (f j)) (success P) := by
  rw [← code_average S,← code_average S f (success P),Finset.expect_div,Finset.mul_expect]
  conv_lhs => rhs; rw [← Fintype.expect_const (ι := J → V) b]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro z _
  rw [Finset.expect_div]
  refine weighted_line ha hl (fun i x => P i (code S f z x)) (code_local S f z hp)
    (fun x => w (code S f z x)/r) (fun _ => div_nonneg (hw _) hr.le) ?_ ?_
  · intro x hx
    rw [hs _ hx,zero_div]
  intro i x
  rw [← Finset.expect_div,code_fiber,div_le_iff₀ hr,one_mul]
  exact hc _ _

end Code

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]

/-- The affine comparison for all finite, possibly nonuniform, product laws. -/
theorem product_line {a b : ℝ} (ha : 0 ≤ a) (hl : ∀ H : Graph k, a*d H+b ≤ t H)
    (S : Fin (k+1) → Set J) {P : Fin (k+1) → (∀ j, C j) → Prop} (hp : LocalRows S P)
    (p : ∀ j, C j → ℝ) (h₀ : ∀ j x, 0 ≤ p j x) (h₁ : ∀ j, ∑ x, p j x = 1)
    (w : (∀ j, C j) → ℝ) (hw : ∀ z, 0 ≤ w z) (hs : ∀ z, ¬ (∀ i, P i z) → w z = 0)
    (hc : ∀ i z, mass (freeze p (S i) z) w ≤ 1) :
    a * mass p w + b ≤ mass p (success P) := by
  choose f hf using fun j => slot_limit (p j) (h₀ j) (h₁ j)
  let q : ℕ → ∀ j, C j → ℝ := fun n j => frequency (f j n)
  have hq : ∀ j c, Tendsto (fun n => q n j c) atTop (𝓝 (p j c)) := hf
  have hr (r : ℝ) (hr : 1 < r) : a * (mass p w / r) + b ≤ mass p (success P) := by
    have he : ∀ᶠ n in atTop, ∀ i z, mass (freeze (q n) (S i) z) w ≤ r :=
      eventually_all.mpr fun i => eventually_all.mpr fun z =>
        (frozen_limit hq w (S i) z).eventually (ge_mem_nhds ((hc i z).trans_lt hr))
    apply le_of_tendsto_of_tendsto (((mass_limit hq w).div_const r).const_mul a |>.add_const b)
      (mass_limit hq (success P))
    exact he.mono fun n hn => share_line S ha hl (fun j => f j n) hp w hw hs
      (zero_lt_one.trans hr) hn
  have ht : Tendsto (fun r : ℝ => a*(mass p w / r) + b) (𝓝[>] 1)
      (𝓝 (a * mass p w + b)) := by
    simpa only [div_one,Pi.div_apply] using (((tendsto_const_nhds (x := mass p w)).div
      (show Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds) one_ne_zero).const_mul a).add_const b
  exact le_of_tendsto ht (Eventually.mono self_mem_nhdsWithin fun r h => hr r h)

end Szemeredi.Simplex
