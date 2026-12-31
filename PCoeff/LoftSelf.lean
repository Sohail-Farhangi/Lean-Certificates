module

public import PCoeff.LoftBalance
public import PCoeff.ArcPair

/-! # Self-visits and the two endpoint ranks -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


theorem visits_eq (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : Run p x f n d a)
    (h : follows p x U y b) :
    rank (p.iet x) n a b + pay (p.iet x) a d y U.length =
      rank (p.iet x) n a y + p.jump f ⬝ᵥ vector U := by
  induction U generalizing y with
  | nil =>
    change y = b at h
    subst b
    simp [pay,vector,dotProduct,Rauzy.visits]
  | cons i U ih =>
    have ht := ih h.2
    have he := ha.jump hp hx h.1
    rw [show y + p.jump x i = p.iet x y from (hp.iet_apply hx h.1).symm] at he
    have h₀ : pay (p.iet x) a d y 1 = band a d (p.iet x y) := by simp [pay]
    rw [List.length_cons,Nat.add_comm,pay_add,h₀,Function.iterate_one,
      cons_vector,dotProduct_add,Traverse.Region.vector_one,dotProduct_single,mul_one]
    linarith only [ht,he]

theorem self (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : Run p x f n d a) :
    rank (p.iet x) n a (a-d) + pay (p.iet x) a d a n = rank (p.iet x) n a a := by
  obtain ⟨U,h,rfl,rfl⟩ := ha
  have he := visits_eq hp hx (show Run p x (vector U) U.length d a from ⟨U,h,rfl,rfl⟩) h
  have hh := Prism.Hinge.Strand.Arc.perpendicular hp (vector U)
  rw [Prism.Hinge.Strand.Arc.dual hp,hh,add_zero] at he
  exact he

end Loft
end Relay
end RankBand
end PMix.Fixed
