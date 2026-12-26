module

public import IET.LocalFuture

/-!
# Composition of finite geometric inductions

A walk in the induced exchange is expanded letter by letter. Between
letters, the skip condition is tested against the smaller base. Inside a
substituted word, even the larger base is avoided.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Compress IET.Return
open scoped Topology Function

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {L : Layout ι} {P : Layout κ} {Q : Layout τ} {C D : Base}
  {s t : Set ℝ} {w v : List ι} {u a : ℝ}

namespace Walk

theorem append (hw : Walk L C s u w)
    (hs : ∀ z ∈ s, C.coord z + (u + cost L.shift w) ∉ C.J)
    (hv : Walk L C s (u + cost L.shift w) v) :
    Walk L C s u (w ++ v) := by
  induction hw with
  | single inside =>
    simp only [cost_cons, cost_nil, add_zero] at hv hs
    exact .cons inside hs hv
  | cons inside skip _ ih =>
    rw [cost_cons, ← add_assoc] at hv
    simp only [cost_cons, ← add_assoc] at hs
    apply Walk.cons inside skip
    exact ih (fun z hz => by simpa only [add_assoc] using hs z hz) hv

theorem rebase (hw : Walk L C s u w) (hs : ∀ z ∈ t, D.coord z + a ∈ s) :
    Walk L (C.sub D) t (C.a * a + u) w := by
  have he (z b : ℝ) :
      (C.sub D).coord z + (C.a * a + b) = C.coord (D.coord z + a) + b := by
    rw [Base.coord_sub]
    unfold Base.coord
    ring
  induction hw with
  | single inside =>
    apply Walk.single
    intro z hz
    rw [he]
    exact inside _ (hs z hz)
  | cons inside skip _ ih =>
    refine Walk.cons (fun z hz => ?_) (fun z hz => ?_) ?_
    · rw [he]
      exact inside _ (hs z hz)
    · rw [add_assoc (C.a * a), he]
      exact fun h => skip _ (hs z hz) (C.sub_le D h)
    · rw [add_assoc]
      exact ih

end Walk

omit [Fintype ι] [Fintype κ] in
theorem cost_flat {A : Type} [AddMonoid A] (g : ι → A) (f : κ → List ι)
    (v : List κ) : cost g (v.flatMap f) = cost (fun i => cost g (f i)) v := by
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.flatMap_cons, cost_cons, ← ih]
    simp [cost]

omit [Fintype ι] [Fintype κ] in
theorem cost_scaled (g : ι → ℝ) (f : κ → List ι) (h : κ → ℝ) (c : ℝ)
    (he : ∀ i, cost g (f i) = c * h i)
    (v : List κ) : cost g (v.flatMap f) = c * cost h v := by
  rw [cost_flat]
  induction v with
  | nil => simp
  | cons i v ih => rw [cost_cons, cost_cons, he, ih, mul_add]

namespace Induction

variable (I : Induction L P C) (J : Induction P Q D)

theorem expand {v : List κ} (hw : Walk P D s u v) :
    Walk L (C.sub D) s (C.a * u) (v.flatMap I.word) := by
  induction hw with
  | @single u i inside =>
    have h := (I.walk i).rebase inside
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, add_zero] using h
  | @cons u i w inside skip _ ih =>
    have h := (I.walk i).rebase inside
    rw [add_zero] at h
    rw [List.flatMap_cons]
    apply h.append
    · intro z hz
      rw [I.shift, ← mul_add, Base.coord_sub]
      have he : C.coord (D.coord z) + C.a * (u + P.shift i) =
          C.coord (D.coord z + (u + P.shift i)) := by
        unfold Base.coord
        ring
      rw [he, Base.mem_sub]
      exact skip _ hz
    · rw [I.shift, ← mul_add]
      exact ih

/-- First induce by I, then by J. -/
def followedBy : Induction L Q (C.sub D) where
  word k := (J.word k).flatMap I.word
  walk k := by simpa only [mul_zero] using I.expand (J.walk k)
  shift k := by
    rw [cost_scaled L.shift I.word P.shift C.a I.shift, J.shift, ← mul_assoc]
    rfl

theorem followedBy_word (j : τ) :
    (I.followedBy J).word j = (J.word j).flatMap I.word := rfl

theorem followedBy_roof (r : ι → ℝ) : (I.followedBy J).roof r = J.roof (I.roof r) := by
  funext j
  change C.a * D.a * cost r ((J.word j).flatMap I.word) = D.a * cost (I.roof r) (J.word j)
  rw [cost_flat]
  have he (v : List κ) : cost (I.roof r) v =
      C.a * cost (fun i => cost r (I.word i)) v := by
    induction v with
    | nil => simp
    | cons i v ih => rw [cost_cons, cost_cons, ih, mul_add]; rfl
  rw [he]
  ring

/-- The identity arrow records a one-letter word at each branch. -/
def whole : Base := ⟨0,1,zero_lt_one,le_rfl,by norm_num⟩

def identity (L : Layout ι) : Induction L L whole where
  word i := [i]
  walk _ := Walk.single fun z hz => by simpa [Base.coord,whole] using hz
  shift i := by simp [whole]

theorem identity_area (L : Layout ι) : (identity L).Area := by simp [Area,identity,whole,L.sum]

end Induction

end IET.Chart

end
