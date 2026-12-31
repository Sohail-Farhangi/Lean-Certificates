module

public import PCoeff.RainPay
public import PCoeff.RankFaithful

/-! # Weak agreement at every cut carrying a large interior -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


open Prism.Hinge.Strand

theorem ordered (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hz : ∀ i, height p z i ≤ 1)
    (hd : 0 < d) (hf : Prism.Faithful p)
    (ht : Terminal q.top i) (hb : Terminal q.bottom j) {w : Fin k}
    (hn : 0 ≤ height q (undo M z) w)
    (hl : volumeLoss p x f (-d) < height q (undo M z) w * (y w - 2*d)) :
    (y j ≤ y i → undo M f j ≤ undo M f i) ∧ (y i ≤ y j → undo M f i ≤ undo M f j) := by
  have hc (t : ℝ) : ¬ good q y (undo M f) (-d) ⊆ Ico t (t+d) :=
    fun hh ↦ hl.not_ge (pay_strip h hp hw hx hz hd.le hn hh)
  have hu := hf.transport hp h
  have hy := (h.width_iff.mp hw).1
  constructor
  · obtain ⟨a,ha,_⟩ := not_subset.mp (hc 0)
    exact (comparison (h.valid hp) hy (faithful_run hu hd ha) ht hb hd.le).1
  intro hei
  by_contra! hev
  exact hc (position q.bottom y j) (fun _ ha ↦
    conflict (h.valid hp) hy (faithful_run hu hd ha) ht hb hd.le hei hev)

end Rain
end Harbor
end RankBand
end PMix.Fixed
