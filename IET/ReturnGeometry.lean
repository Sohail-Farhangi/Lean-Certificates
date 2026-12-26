module
public import IET.Regular
public import Mathlib.Data.Set.Card

/-! # First return to an arbitrary open interval: control by finitely many targets -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology Interval

namespace IET.Return
variable {a b x y l r : ℝ} {T : ℝ → ℝ} {J F : Set ℝ} {μ : Measure ℝ} {n m : ℕ}

/-- A regular trajectory starting in the base, stopped no later than first return.
No condition is imposed on the terminal point. -/
structure Prefix (a b : ℝ) (T : ℝ → ℝ) (J : Set ℝ) (x : ℝ) (n : ℕ) : Prop where
  start : x ∈ J
  reg : ∀ i < n, Regular a b T (T^[i] x)
  avoids : ∀ i, 0 < i → i < n → T^[i] x ∉ J

structure First (a b : ℝ) (T : ℝ → ℝ) (J : Set ℝ) (x : ℝ) (n : ℕ) : Prop
    extends Prefix a b T J x n where
  pos : 0 < n
  hit : T^[n] x ∈ J

theorem Prefix.le (h : Prefix a b T J x n) (hm : m ≤ n) : Prefix a b T J x m :=
  ⟨h.start, fun i hi => h.reg i (hi.trans_le hm),
    fun i hp hi => h.avoids i hp (hi.trans_le hm)⟩

theorem First.le (h : First a b T J x n) (h' : Prefix a b T J x m) : m ≤ n :=
  le_of_not_gt fun he => h'.avoids n h.pos he h.hit

theorem First.unique (h : First a b T J x n) (h' : First a b T J x m) : n = m :=
  le_antisymm (h'.le h.toPrefix) (h.le h'.toPrefix)

theorem backwards (h : IntervalModel a b μ T)
    (hx : Prefix a b T J x n) (hy : Prefix a b T J y m)
    (he : T^[n] x = T^[m] y) (h₀ : n = 0 ↔ m = 0) : x = y ∧ n = m := by
  induction n generalizing m with
  | zero =>
    obtain rfl := h₀.mp rfl
    exact ⟨he, rfl⟩
  | succ n ih =>
    cases m with
    | zero => exact (Nat.succ_ne_zero _ (h₀.mpr rfl)).elim
    | succ m =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at he
      have hh := h.injective_regular (hx.reg n (by omega)) (hy.reg m (by omega)) he
      have eq : n = 0 ↔ m = 0 := by
        constructor
        · rintro rfl
          by_contra hm
          apply hy.avoids m (Nat.pos_of_ne_zero hm) (by omega)
          rw [← hh]
          exact hx.start
        · rintro rfl
          by_contra hn
          apply hx.avoids n (Nat.pos_of_ne_zero hn) (by omega)
          rw [hh]
          exact hy.start
      obtain ⟨h₁,h₂⟩ := ih (hx.le (by omega)) (hy.le (by omega)) hh eq
      exact ⟨h₁, congrArg Nat.succ h₂⟩

theorem Prefix.disjoint (h : IntervalModel a b μ T)
    (hx : Prefix a b T J x n) (hy : Prefix a b T J y m)
    {i j : ℕ} (hi : i < n) (hj : j < m)
    (he : T^[i] x = T^[j] y) : x = y ∧ i = j := by
  apply backwards h (hx.le hi.le) (hy.le hj.le) he
  constructor
  · rintro rfl
    by_contra hh
    apply hy.avoids j (Nat.pos_of_ne_zero hh) hj
    rw [← he]
    exact hx.start
  · rintro rfl
    by_contra hh
    apply hx.avoids i (Nat.pos_of_ne_zero hh) hi
    rw [he]
    exact hy.start

/-- Mark the last backward visit to the base for each target. -/
theorem barriers (h : IntervalModel a b μ T) (J : Set ℝ) (hf : F.Finite) :
    ∃ B : Set ℝ, B.Finite ∧ B.ncard ≤ 2 * F.ncard ∧
      ∀ x ∉ B, ∀ n, Prefix a b T J x n → T^[n] x ∉ F := by
  classical
  let P (z w : ℝ) := ∃ k : ℕ, 0 < k ∧ Prefix a b T J w k ∧ T^[k] w = z
  have e (z : ℝ) : ∃ w : ℝ, (∃ v, P z v) → P z w := by
    by_cases hz : ∃ v, P z v
    · exact ⟨hz.choose, fun _ => hz.choose_spec⟩
    · exact ⟨0, fun he => (hz he).elim⟩
  choose q hq using e
  refine ⟨F ∪ q '' F, hf.union (hf.image q), ?_, ?_⟩
  · rw [two_mul]
    exact (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_image_le hf) _)
  intro w hw k hp hk
  by_cases he : k = 0
  · subst k
    exact hw (Or.inl hk)
  have hh : P (T^[k] w) w := ⟨k, Nat.pos_of_ne_zero he, hp, rfl⟩
  obtain ⟨j,hj,hj',he'⟩ := hq _ ⟨w,hh⟩
  exact hw (Or.inr ⟨_, hk, (backwards h hj' hp he' (by omega)).1⟩)

end IET.Return
