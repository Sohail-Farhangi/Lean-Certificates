module

public import PCoeff.ClockOffset
public import PCoeff.InitialOrder

/-! # The all-ones clock after the opening top win -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}


def Absolute (p : Rows (Fin k)) :=
  ∀ z : Fin k → ℝ, height p z = 0 → ∑ i, z i = 0

theorem after_top (hp : p.Valid) (hne : i ≠ j)
    (ht : p.top = (i::u) ++ [j]) (hb : p.bottom = j::i::w) : Absolute p := by
  intro z hz
  have hj : z j = 0 := by
    have he := congrFun hz i
    simp [height_eq,Suspend.up,dn,ht,hb,position,hne] at he
    exact he
  have hn := hp.1
  rw [ht] at hn
  have hh : j ∉ i::u := fun h ↦ hn.disjoint h List.mem_cons_self
  have he := congrFun hz j
  rw [height_eq,Suspend.up,dn,ht,hb,position_at _ _ hh] at he
  rw [← spanLen_full hp.1 (fun a ↦ (hp.2.2 a).1),ht,spanLen_append]
  simpa [spanLen,hj,position] using he

theorem Absolute.kills (h : Absolute p) (hw : Walk p l r) (hp : p.Valid)
    (hz : height r z = 0) : tick l ⬝ᵥ z = 0 := by
  rw [tick,← dotProduct_mulVec]
  simpa [dotProduct] using h _ (ker_walk hw hp hz)

theorem Absolute.exact_time (h : Absolute p) (hw : Walk p l r) (hp : p.Valid)
    (he : same r u w) : time l u = time l w := by
  have ht := h.kills hw hp he
  rw [dotProduct_sub,← time_eq,← time_eq,sub_eq_zero] at ht
  exact_mod_cast ht

end Clock

end PMix.Fixed
