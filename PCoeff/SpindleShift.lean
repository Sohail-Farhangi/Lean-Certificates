module

public import PCoeff.TideReport
public import PCoeff.HarborRim

/-! # A string of complete turns before a distinguished encounter -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


structure StringAt (q : Rows (Fin k)) (y : Fin k → ℝ) (i : Fin k)
    (g u : ℝ) (n : ℕ) : Prop where
  drift : q.jump y i = -g
  fit : ∀ o : ℕ, 0 < o → o ≤ n → u+o*g ∈ piece q.top y i

theorem StringAt.shift (hs : StringAt q y i g u n)
    (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hm : m ≤ n) :
    (p.iet x)^[m*(itinerary l i).length] (u+n*g) = u+↑(n-m:ℕ)*g := by
  have hj : position q.bottom y i - position q.top y i = -g := hs.drift
  induction m with
  | zero => simp
  | succ m ih =>
    have ha := hs.fit (n-m) (by omega) (by omega)
    rw [Nat.succ_mul,add_comm,Function.iterate_add_apply,ih (by omega),
      ending (read_letter h hp hw ha),(h.valid hp).iet_apply (h.width_iff.mp hw).1 ha,
      hj,show n-m=n-(m+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    ring

end Spindle
end RankBand
end PMix.Fixed
