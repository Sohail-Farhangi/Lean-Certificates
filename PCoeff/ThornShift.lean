module

public import PCoeff.RainTile
public import PCoeff.HarborRim

/-! # A common word limits the breadth of the swept part of a tile -/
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


open Prism.Hinge.Rank

theorem together (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hU : follows p x U a c) (hV : follows p x U b t)
    (hm : m ≤ U.length) :
    (p.iet x)^[m] b - (p.iet x)^[m] a = b - a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he : m < U.length := hm
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      step_diff hp hx (leg hU _ he) (leg hV _ he),ih he.le]

theorem thin (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i)
    (ha : a ∈ tile p x f n d t) (hb : b ∈ tile p x f n d t)
    (hs : b ∈ sweep (p.iet x) (base x) (near p x s) n) : b - a < s := by
  obtain ⟨ha,⟨U,hU,lU,hf⟩,h₁⟩ := ha
  obtain ⟨hb,⟨V,hV,lV,hg⟩,h₂⟩ := hb
  obtain ⟨m,hm,he,_⟩ := mem_iUnion₂.mp hs
  have hl := Finset.mem_range.mp hm
  have hv : U = V := by
    cases n with
    | zero => omega
    | succ n =>
      exact word hp hx hU hV lU lV (hf.trans hg.symm) (orbit_inj hp hx hi hz ha)
        (orbit_inj hp hx hi hz hb) (h₁.trans h₂.symm)
  subst V
  have hmu : m < U.length := hl.trans_eq lU.symm
  obtain ⟨i,hi',hr⟩ := mem_iUnion.mp he
  have he' := piece_unique hx (leg hV _ hmu) hi' (hp.2.2 _).1 (hp.2.2 i).1
  have hn := (leg hU _ hmu).1
  rw [he'] at hn
  change (p.iet x)^[m] b < position p.top x i + s at hr
  linarith only [hn,hr,together hp hx hU hV hmu.le]

end Rain
end Harbor
end RankBand
end PMix.Fixed
