module
public import Katznelson.GateSignal

/-! Equal auxiliary labels exclude moving full angles; a single high-rank reversal is also visible. -/
@[expose] public section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

variable {K : Cut} {x u y : View} {r : Record}

theorem no_full {b : ℕ} {e : ℤ} (seg : Segment K r u y b e) (hr : r.last < K.n)
    (hm : ∀ i < K.n, QuietRow K x u r.bit i)
    (h : aux K y = aux K x) (t : ℕ) (ht : masked K r t) :
    y.P t = u.P t ∧ y.bad t = false ∧ u.bad t = false := by
  apply seg.vertical t ht
  intro he
  have ha := signal seg hr (t-r.first) (by unfold masked at ht; omega) he
  have hv := separated (congrArg Prod.fst (congrFun h r.bit))
  have hb := small_G K hm
  have eq : dist (-G K u r.bit) (-G K x r.bit) = dist (G K u r.bit) (G K x r.bit) :=
    dist_neg_neg (G K u r.bit).val (G K x r.bit).val
  have hd := dist_triangle (G K y r.bit) (-G K u r.bit) (-G K x r.bit)
  rw [eq] at hd
  change 1 ≤ dist (G K y r.bit) (-G K x r.bit) at hv
  linarith

theorem pulse {n j : ℕ} (hj : j < n) (f g : ℕ → Spin)
    (hm : ∀ t < n, t ≠ j → g t = f t)
    (he : dist (g j) (-f j) < 1) :
    label (chain n g) ≠ label (chain n f) := by
  intro eq
  have h := separated eq
  let r (k : ℕ) : ℝ := if k = j then dist (g j) (-f j) else 0
  have hd : dist (chain n g) (-chain n f) ≤ ∑ t ∈ Finset.range n, r t := by
    apply chain_reverse n j hj
    intro i hi
    by_cases hs : i = j
    · subst i
      simp [r]
    simp [r,hs,hm i hi hs]
  have hc := h.trans hd
  simp only [r,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left hj] at hc
  exact he.not_ge hc

end Katznelson.Palette
end
