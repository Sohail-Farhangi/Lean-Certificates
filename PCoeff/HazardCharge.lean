module

public import PCoeff.PieceVolume
public import PCoeff.HingeLog

/-! # Logarithmic cost of a move -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Real

def bill (x : Fin k → ℝ) (e : Arrow (Fin k)) := -log (odds e.winner e.loser x)

theorem bill_one (hx : Tall x) (e : Arrow (Fin k)) :
    x e.winner / (x e.loser + x e.winner) ≤ bill x e := by
  have hl := Real.log_le_sub_one_of_pos (hx.odds_pos e.winner e.loser)
  unfold bill
  have hs := hx.odds_add e.winner e.loser
  unfold odds at hs hl ⊢
  rw [add_comm (x e.winner)] at hs
  linarith

theorem bill_pos (hx : Tall x) (e : Arrow (Fin k)) : 0 < bill x e :=
  (div_pos (hx.pos _) (add_pos (hx.pos _) (hx.pos _))).trans_le (bill_one hx e)

def charge (x : Fin k → ℝ) (l : List (Arrow (Fin k))) :=
  log (∏ m, final l x m) - log (∏ m, x m)

theorem charge_pos (hx : Tall x) (l : List (Arrow (Fin k))) : 0 ≤ charge x l :=
  sub_nonneg.mpr (log_le_log hx.prod_pos
    (Finset.prod_le_prod₀ (fun m _ ↦ (hx.pos m).le) (fun m _ ↦ final_mono hx l m)))

theorem charge_cons (hx : Tall x) (e : Arrow (Fin k)) (l : List (Arrow (Fin k))) :
    charge x (e::l) = bill x e + charge (gain e.winner e.loser x) l := by
  have he := congrArg log (hx.odds_prod e.winner e.loser)
  rw [log_mul (hx.odds_pos _ _).ne' (hx.after_gain _ _).prod_pos.ne'] at he
  simp only [charge,final_cons,bill]
  linarith only [he]

end Hazard
end Prism
end PMix.Fixed
