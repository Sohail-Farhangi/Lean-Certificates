module

public import PCoeff.RelayHeads

/-! # Exact balance along an arbitrary comparison segment -/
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


theorem exact_pay (hp : p.Valid) (hx : ∀ i, 0 < x i) (hy : y ∈ base x)
    (ha : Run p x f n d a) (he : Run p x v o d e) (hf : p.jump f = p.jump v) (m : ℕ) :
    delta (p.iet x) n o a e ((p.iet x)^[m] y) + pay (p.iet x) a d y m =
      delta (p.iet x) n o a e y + pay (p.iet x) e d y m := by
  induction m with
  | zero => simp [pay]
  | succ m ih =>
    have hm := (hp.iet_mapsTo hx).iterate m hy
    have hh := balance hp hx hm ha he hf
    rw [Function.iterate_succ_apply']
    have h₀ (t) : pay (p.iet x) t d y (m+1) = pay (p.iet x) t d y m +
        band t d (p.iet x ((p.iet x)^[m] y)) := by
      rw [pay,Finset.sum_range_succ,pay,Function.iterate_succ_apply']
    rw [h₀,h₀]
    linarith only [ih,hh]

def levy (T : ℝ → ℝ) (n l m : ℕ) (a b d : ℝ) :=
  pay T b d a (m+1) - delta T l n b a a

def adjustment (T : ℝ → ℝ) (n l : ℕ) (a b d : ℝ) :=
  pay T b d b l - pay T a d a n

def shade (T : ℝ → ℝ) (n l : ℕ) (a b d t : ℝ) :=
  delta T l n b a t - band a d t

theorem levy_eq (hp : p.Valid) (hx : ∀ i, 0 < x i) (hy : a ∈ base x)
    (hb : Run p x g l d b) (he : Run p x v o d e) (hg : p.jump g = p.jump v)
    (hm : (p.iet x)^[m+1] a = b) (n : ℕ) :
    levy (p.iet x) n l m a b d =
      pay (p.iet x) e d a (m+1) + delta (p.iet x) n o a e a -
        delta (p.iet x) l o b e b := by
  have hh := exact_pay hp hx hy hb he hg (m+1)
  rw [hm] at hh
  unfold levy delta
  unfold delta at hh
  linarith only [hh]

theorem levy_next (hp : p.Valid) (hx : ∀ i, 0 < x i) (hy : a ∈ base x)
    (ha : Run p x f n d a) (hb : Run p x g l d b) (hg : p.jump g = p.jump f)
    (hm : (p.iet x)^[m+1] a = b) (hl : m+1+l = n+(j+1)) :
    levy (p.iet x) n l m a b d + adjustment (p.iet x) n l a b d =
      pay (p.iet x) b d (a-d) (j+1) - delta (p.iet x) l n b a (a-d) := by
  have hh := exact_pay hp hx hy hb ha hg n
  rw [ha.endpt] at hh
  have hw := pay_add (p.iet x) b d a (m+1) l
  rw [hl,pay_add,hm,ha.endpt] at hw
  unfold levy adjustment
  linarith only [hh,hw]

end Loft
end Relay
end RankBand
end PMix.Fixed
