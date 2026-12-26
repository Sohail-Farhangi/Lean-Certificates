module
public import IET.PathMoveLeft
public import IET.EndpointKernel

/-! # The two reflections cancel in the cycle action

In the top endpoint coordinates the reflection is a row permutation.
Both the inverse-transpose pairing and the row-monomial property thus
pass from right moves to left moves.
-/

@[expose] public section
noncomputable section

namespace IET.Endpoint

variable {ι F : Type*} [Field F] {q : ι → Fˣ} {d : Data ι F} {a b : ι}

theorem reflect_rows (M : Subgroup Fˣ) (P : Data ι F → Prop) :
    Rows M P Data.reflect := by
  rintro ⟨i, side⟩
  refine ⟨(i, !side), 1, M.one_mem, fun d _ => ?_⟩
  cases side <;> simp [topValue, Data.reflect]

variable [DecidableEq ι] {M : Subgroup Fˣ}

theorem top_left_rows (a b : ι) (hm : q b ∈ M) :
    Rows M (fun d => Fits q d ∧ cochain q d = 0) (fun d => topLeftMove q d a b) := by
  have h := (top_rows a b hm).comp
    (reflect_rows M (fun d => Fits q d ∧ cochain q d = 0))
    (fun d hd => (reflect_cochain hd.1).trans hd.2)
  exact (reflect_rows M (fun _ => True)).comp h (fun _ _ => trivial)

theorem bottom_left_rows (a b : ι) (hm : q b ∈ M) :
    Rows M (fun d => Fits q d ∧ cochain q d = 0 ∧ d.L a = d.l b)
      (fun d => bottomLeftMove q d a b) := by
  have h := (bottom_rows a b hm).comp
    (reflect_rows M (fun d => Fits q d ∧ cochain q d = 0 ∧ d.L a = d.l b))
    (fun d hd => ⟨reflect_fits hd.1, (reflect_cochain hd.1).trans hd.2.1, hd.2.2⟩)
  exact (reflect_rows M (fun _ => True)).comp h (fun _ _ => trivial)

theorem top_left_axis (he : d.L a = d.l b) (hd : Fits q d) (i : ι) :
    cycle (topLeftMove q d a b) i =
      cycle d i - if i = a then cycle d b / (q b : F) else 0 := by
  have he' : d.reflect.R a = d.reflect.r b := he
  rw [topLeftMove, reflect_cycle, Pi.neg_apply, top_axis he' (reflect_fits hd), reflect_cycle]
  simp only [Pi.neg_apply]
  split_ifs <;> ring

theorem bottom_left_axis (hab : a ≠ b) (d : Data ι F) (q : ι → Fˣ) (i : ι) :
    cycle (bottomLeftMove q d a b) i =
      cycle d i + (if i = a then ((q b : F)-1)*cycle d a else 0) -
        if i = b then (q b : F)*cycle d a else 0 := by
  rw [bottomLeftMove, reflect_cycle, Pi.neg_apply, bottom_axis hab, reflect_cycle]
  simp only [Pi.neg_apply]
  split_ifs <;> ring

variable [Fintype ι]

theorem top_left_pair (hab : a ≠ b) (he : d.L a = d.l b) (hd : Fits q d) (x : ι → F) :
    (∑ i, prefixAct (invGain q) a b b x i * cycle (topLeftMove q d a b) i) =
      ∑ i, x i * cycle d i := by
  have he' : d.reflect.R a = d.reflect.r b := he
  rw [topLeftMove, reflect_cycle]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    top_pair hab he' (reflect_fits hd) x, reflect_cycle, neg_neg]

theorem bottom_left_pair (hab : a ≠ b) (d : Data ι F) (q : ι → Fˣ) (x : ι → F) :
    (∑ i, prefixAct (invGain q) a b a x i * cycle (bottomLeftMove q d a b) i) =
      ∑ i, x i * cycle d i := by
  rw [bottomLeftMove, reflect_cycle]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    bottom_pair hab d.reflect q x, reflect_cycle, neg_neg]

end IET.Endpoint
end
