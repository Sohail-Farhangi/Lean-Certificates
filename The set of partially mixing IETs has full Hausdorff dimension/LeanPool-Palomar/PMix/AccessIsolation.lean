module

public import PMix.AccessWindow
public import PMix.AccessSizes

/-! # The isolation bound with no assumption of periodicity -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

variable {E : Set (P.rows A 0).Points} {ε R : ℝ}

theorem from_motion (hε : 0 < ε) (hR : 0 < R)
    (hm : MeasurableSet E) (he : (P.rows A 0).Layer E)
    (hd : ∀ s : ℝ, R < s → 2*ε < (P.rows A 0).area.real ((P.rows A 0).fault E s))
    (S : Sizes D δ ε) (M : Net S.a)
    {ν : P.Law A} (h : P.Transport A ν) (hv : ∀ j, A.Joining (P.pt j) (ν j))
    (hc : ∃ r > 0, ∃ᶠ j in atTop, Isolation.mass (ν j) (P.rows A j).dy r <
      M.quota (n+1) * M.quota (n+1)) :
    S.k/4/(2*S.L) < (ν 0).real ((P.rows A 0).clash E) := by
  rw [div_lt_iff₀ (mul_pos zero_lt_two S.length)]
  refine P.isolated A M S.length S.room S.pos S.short h hv hm he (R := R) ?_ hc
  filter_upwards [eventually_ge_atTop S.d] with j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm S.d]
  exact P.fill_at A hm he hε hR hd S.d S.window S.shift S.payoff i

end Path
end PMix.Reversal.Atlas
