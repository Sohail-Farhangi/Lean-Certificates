module

public import PCoeff.DeckRead

/-! # Comparison with the critical weight of the unwrapped word -/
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

theorem bill (w : List (ι ⊕ η)) :
    (w.map D.law.free).prod ≤ exp (C*w.length) * G.wt G.b (D.join w) := by
  induction w with
  | nil =>
    change 1 ≤ exp (C*(0:ℕ)) * exp (-G.b * G.roof 0 Fin.elim0)
    simp [G.unit]
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons]
    have hw := (G.wt_pos G.b (D.item i).word).le
    apply (mul_le_mul (D.price i) ih (List.prod_nonneg (fun a ha ↦ by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      exact (D.law.pos _).le)) (mul_nonneg (exp_pos _).le hw)).trans
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
      exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (G.wt_lower G.ab.le (D.item i).word (D.join w)) (by positivity))
    exact le_of_eq (by ring)

end Pack

end Deck

end PMix.Fixed
