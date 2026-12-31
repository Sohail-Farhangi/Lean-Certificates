module

public import PCoeff.RidingGrid
public import PCoeff.RankFind

/-! # No orbit repetitions at independent widths with a positive roof -/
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


theorem orbit_word (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : a ∈ base x) (m : ℕ) :
    ∃ U, follows p x U a ((p.iet x)^[m] a) ∧ U.length=m ∧ (p.iet x)^[m] a ∈ base x := by
  induction m generalizing a with
  | zero => exact ⟨[],rfl,rfl,ha⟩
  | succ m ih =>
    obtain ⟨i,hi⟩ := hp.top_cover ha
    obtain ⟨U,hf,hl,hm⟩ := ih (hp.iet_mem hx hi)
    rw [Function.iterate_succ_apply]
    exact ⟨i::U,⟨hi,hf⟩,by simp [hl],hm⟩

theorem loop_empty (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hf : follows p x U a a) : U = [] := by
  have he := endpoint hp hx hf
  have hh : height p (vector U) = 0 := by
    have hy := Defect.Riding.read_jump hp hi (U:=[]) (V:=U)
      (by change 0 = _; linarith only [he])
    rw [← hy]
    ext; simp [vector,visits]
  exact Edge.cost_zero hz (orthogonal hp hh z)

theorem orbit_inj (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (ha : a ∈ base x) :
    Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a) := by
  have hh (l m : ℕ) (h : l < m) : (p.iet x)^[l] a ≠ (p.iet x)^[m] a := by
    intro he
    obtain ⟨_,_,_,hl⟩ := orbit_word hp hx ha l
    obtain ⟨U,hU,hv,_⟩ := orbit_word hp hx hl (m-l)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le,← he] at hU
    rw [loop_empty hp hx hi hz hU,List.length_nil] at hv
    omega
  intro i j he
  exact le_antisymm (not_lt.mp fun h ↦ hh j i h he.symm) (not_lt.mp fun h ↦ hh i j h he)

end RankBand

end PMix.Fixed
