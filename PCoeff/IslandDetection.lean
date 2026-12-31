module

public import PCoeff.IslandThick
public import PCoeff.IslandClip

/-! # Sparse prefixes and the exact overlap dichotomy -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

variable (T : Layout Q P K)
include T


open PMix.Window.Mixed

theorem detection {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ b, ¬ sparse (plan Y Q P) a b n →
      ∃ i m, 0 < b ∧ Slice Q P K b n i m ∧ a*n < m := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/a)
  have hm : 0 < d := by exact_mod_cast (show (0:ℝ) < d from lt_trans (by positivity) hd)
  filter_upwards [eventually_ge_atTop (d * volume Q d)] with n hn b hb
  rw [thin_iff,not_le] at hb
  have hc := multiply_card ((div_lt_iff₀ ha).mp hd).le hb hm
  obtain ⟨i,_,ht,hg,hs⟩ := thick T hn hc
  obtain ⟨m,h⟩ := clip ht hg hs
  refine ⟨i,m,?_,h,by rwa [h.card]⟩
  obtain ⟨j,hj,hon⟩ := ht
  have := T.first i
  have := hon.1
  omega

theorem sparse_prefix {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, sparse (plan Y Q P) a 0 n := by
  filter_upwards [detection Y T ha] with n hn
  by_contra hh
  obtain ⟨_,_,hz,_⟩ := hn 0 hh
  exact (lt_irrefl _ hz)

end Islands

end PMix.Fixed
