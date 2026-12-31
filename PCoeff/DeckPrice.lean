module

public import PCoeff.DeckSame
public import PCoeff.DeckBill
public import PCoeff.DeckShapes

/-! # All chronological patterns together cost at most an exponential factor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

namespace Pack
variable (D : Pack G C ρ n ι η)

open Radial
variable {d q : ℕ} {x : Space d} {r : ℝ} (V : Plane G d)

theorem all_weights (s : Finset (List (ι ⊕ η))) (hr : 0 < r)
    (ht : ∀ w ∈ s, D.Touch V w x r) (hl : ∀ w ∈ s, w.length = m) :
    ∑ w ∈ s, G.wt G.b (D.join w) ≤ 2^m * (V.cost * r^(d-1)) := by
  apply by_shapes s (fun w ↦ w.map tag) _ (fun _ ↦ (G.wt_pos _ _).le)
    (fun i hi ↦ (List.length_map _).trans (hl i hi)) (mul_nonneg V.cost_nn (by positivity))
  intro p
  exact D.same V _ hr (fun w hw ↦ ht w (Finset.mem_filter.mp hw).1)
    (fun _ hw ↦ (Finset.mem_filter.mp hw).2)

def tax (C : ℝ) := 1+C+log 2

theorem combined_price (s : Finset (List (ι ⊕ η))) (hr : 0 < r)
    (ht : ∀ w ∈ s, D.Touch V w x r) (hl : ∀ w ∈ s, w.length = m) :
    ∑ w ∈ s, exp (w.length:ℝ) * (w.map D.law.free).prod ≤
      exp (tax C*m) * (V.cost * r^(d-1)) := by
  apply le_trans (b := exp m * (exp (C*m) * ∑ w ∈ s, G.wt G.b (D.join w)))
  · rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    rw [← hl w hw]
    exact mul_le_mul_of_nonneg_left (D.bill _) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (D.all_weights V s hr ht hl) (exp_pos _).le) (exp_pos _).le).trans_eq
  rw [tax,add_mul,add_mul,one_mul,exp_add,exp_add,mul_comm (log _),
    exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  ring

end Pack

end Deck

end PMix.Fixed
