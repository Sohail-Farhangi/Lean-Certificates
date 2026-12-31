module

public import PCoeff.IslandHit

/-! # Reduction of dense windows to the transition and interior estimates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}


def Rescue (Q P : ℕ → ℕ) (K : ℕ) (H : ℕ → Row k) (B a η : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ b n i, Slice Q P K b n i m →
    ∀ t ∈ band B (H b), a*m < ((hits H η t b n).card:ℝ)

theorem full_bands (T : Layout Q P K)
    (hs : SparseHits D h (plan Y Q P) ω)
    (hp : 0 < a) (hr : Rescue Q P K (height A h ω) D.B a η) :
    ∀ᶠ n : ℕ in atTop, ∀ b, ∀ t ∈ band D.B (height A h ω b),
      (min 1 a * D.a)*n < ((hits (height A h ω) (min D.η η) t b n).card:ℝ) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hr
  have ha := D.frac
  have hu := (tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually
    (eventually_ge_atTop (M:ℝ))
  filter_upwards [hs,detection Y T ha,hu] with n hn hd hx b t ht
  by_cases hb : sparse (plan Y Q P) D.a b n
  · have he := (hn b hb).1 t ht
    rw [mul_assoc]
    exact (lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (min_le_left _ _)) he).trans_le
      (Nat.cast_le.mpr (inc_hits _ _ _ (min_le_left _ _) le_rfl))
  obtain ⟨i,m,_,hg,he⟩ := hd b hb
  have hm : M ≤ m := by exact_mod_cast hx.trans he.le
  have hi := hM m hm b n i hg t ht
  rw [mul_assoc]
  exact (lt_of_le_of_lt (mul_le_mul (min_le_right _ a) he.le
    (by positivity) hp.le) hi).trans_le (Nat.cast_le.mpr (inc_hits _ _ _ (min_le_right _ _) le_rfl))

end Islands

end PMix.Fixed
