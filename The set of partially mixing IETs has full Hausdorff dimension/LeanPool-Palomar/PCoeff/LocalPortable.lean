module

public import PCoeff.LocalTransfer
public import PCoeff.LocalForget
public import PCoeff.LocalizeTest

/-! # A single finite-word obstruction for every nonnegative incoming height -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

def Detects (T : Settings A) (r : ℕ) (E : ℕ → List ι → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ u w : List ι, u.length = r*n → w.length = n →
    ¬ E (r*n+n) (u++w) → ∀ x : Row k, (∀ j, 0 ≤ x j) → 0 < total x →
      ∀ t ∈ band T.B (x ᵥ* multiply A u),
        T.a*n < ((visits A (T.η/2) (x ᵥ* multiply A u) t w n).card:ℝ)

theorem portable (q : Active P A δ) (T : Settings A) {h : Row k}
    (hh : Direction δ h) (ht : RareTest P (miss T h)) :
    ∃ (r : ℕ) (E : ℕ → List ι → Prop), Scarce P E ∧ Detects T r E := by
  obtain ⟨r,hr⟩ := forget q T
  refine ⟨r,_,localize ht r,?_⟩
  filter_upwards [hr] with n hn
  intro u w hu _ he x hx tx t htx
  rw [delay_eq _ _ _ _ _ hu] at he
  have hm := Admissible.words q.rich.adm u
  obtain ⟨s,hs,hs'⟩ := adjust (tx.trans_le (hm.inc hx)) (hh.image hm).pos htx
  have hb := (show 0 ≤ T.B from (by norm_num : (0:ℝ) ≤ 2).trans T.two)
  have hv := transfer T q.rich.adm w ((mul_le_mul_of_nonneg_left hs' (pow_nonneg hb n)).trans
    (hn u hu x h hx tx hh.nonneg hh.pos))
  apply lt_of_not_ge
  intro hc
  exact he ⟨s,hs,(Nat.cast_le.mpr (Finset.card_le_card hv)).trans hc⟩

end PMix.Fixed.LocalTest
