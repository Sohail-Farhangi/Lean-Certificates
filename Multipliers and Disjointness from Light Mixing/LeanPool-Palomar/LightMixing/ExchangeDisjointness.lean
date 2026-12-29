module

public import LightMixing.FiveIntervals
public import LightMixing.IntervalConstruction

@[expose] public section

/-! ## LightMixing.ExchangeThreeCut -/

/-! # Reversing each finite tower swaps the two possible spacer choices -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.ThreeCut

noncomputable section

open Exchange (inverse time)

variable {X : Type} [MeasurableSpace X] {S : Mixing.System Z X}
    {e : ℕ → Bool} (d : Data S e)

namespace Data

def flipped (n i : ℕ) := d.L n (height n - 1 - i)

theorem flipped_union (n : ℕ) : tower d.flipped n = tower d.L n := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨height n-1-i,by omega⟩,hi⟩
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  refine mem_iUnion.mpr ⟨⟨height n-1-i,by omega⟩,?_⟩
  change x ∈ d.L n (height n-1-(height n-1-i))
  rwa [show height n-1-(height n-1-i.val) = i.val by omega]

def reversed : Data (inverse S) (fun n ↦ !(e n)) where
  L := d.flipped
  meas := fun _ _ ↦ d.meas _ _
  disjoint := fun n i j hi hj he ↦
    d.disjoint _ _ _ (by omega) (by omega) (by omega)
  shift := by
    intro n i k hi
    have he := d.shift n (height n-1-(i+k)) k (by omega)
    rw [show height n-1-(i+k)+k = height n-1-i by omega] at he
    unfold flipped
    rw [← he,← preimage_comp]
    have h : move S k ∘ move (inverse S) k = id :=
      (S.act_mul (time k) (time k)⁻¹).symm.trans (by rw [mul_inv_cancel,S.act_one])
    rw [h,preimage_id]
  cut := by
    intro n i hi
    unfold flipped
    rw [d.cut n _ (by omega),height_succ]
    cases h : e n <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ite_true,ite_false] <;>
      rw [show 3*height n+1-1-i = 2*height n+1+(height n-1-i) by omega,
        show 3*height n+1-1-(2*height n+1+i) = height n-1-i by omega] <;>
      first
      | rw [show 3*height n+1-1-(height n+0+i) = height n+1+(height n-1-i) by omega]
        ac_rfl
      | rw [show 3*height n+1-1-(height n+1+i) = height n+0+(height n-1-i) by omega]
        ac_rfl
  exhaust := by
    simp only [d.flipped_union]
    exact d.exhaust
  approximate := by
    intro A ha ε hε
    filter_upwards [d.approximate A ha ε hε] with n hn
    obtain ⟨E,hE,hu,hh⟩ := hn
    exact ⟨E,hE,fun i hi ↦ hu (height n-1-i) (by omega),hh⟩

include d in
theorem disjoint_inverse [StandardBorelSpace X] : Mixing.Disjoint S (inverse S) := by
  apply d.disjoint_of_different d.reversed
  exact (Eventually.of_forall (fun n ↦ by cases h : e n <;> decide)).frequently

end Data
end
end LightMixing.ThreeCut
end

/-! ## LightMixing.ExchangeExtensions -/

/-! # The consequence following Theorem 5.5 for the three systems of Theorem 5.2 -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

local instance : Countable Z := Multiplicative.toAdd.injective.countable

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {S : Mixing.System Z X} {T : Mixing.System Z Y}

theorem inverse_mild (h : IsMildlyMixing S.koopmanZeroRep) :
    IsMildlyMixing (inverse S).koopmanZeroRep := by
  rintro f ⟨g,hg,hf⟩
  exact h f ⟨fun n ↦ (g n)⁻¹,inv_injective.tendsto_cofinite.comp hg,hf⟩

def inverse_factor (F : FactorMap T S) : FactorMap (inverse T) (inverse S) where
  toFun := F.toFun
  preserves := F.preserves
  equivariant g := F.equivariant g⁻¹

variable [StandardBorelSpace X] [StandardBorelSpace Y]

theorem extension_inverse (F : FactorMap T S) (hf : FiniteFibreModel T.measure F.toFun)
    (hm : IsMildlyMixing T.koopmanZeroRep) (hd : Mixing.Disjoint S (inverse S)) :
    Mixing.Disjoint T (inverse T) :=
  disjoint_finite_extensions F (inverse_factor F) hf hf hm (inverse_mild hm) hd

def AvoidsThree (S : Mixing.System Z X) : Prop :=
  Mixing.Disjoint S (inverse S) ∧ ∀ V, Three V → Mixing.Disjoint S V

theorem chain {e : ℕ → Bool} (d : ThreeCut.Data S e)
    (c : SignCocycle S) (b : SignCocycle c.system)
    (hc : IsMildlyMixing c.system.koopmanZeroRep)
    (hb : IsMildlyMixing b.system.koopmanZeroRep) :
    AvoidsThree S ∧ AvoidsThree c.system ∧ AvoidsThree b.system := by
  have hd := d.disjoint_inverse
  have hs := extension_inverse c.projection c.finite_model hc hd
  have hl := extension_inverse b.projection b.finite_model hb hs
  exact ⟨⟨hd,fun _ h ↦ disjoint_three d.mild hd h⟩,⟨hs,fun _ h ↦ disjoint_three hc hs h⟩,
    ⟨hl,fun _ h ↦ disjoint_three hb hl h⟩⟩

theorem threecut_consequence (e : ℕ → Bool) :
    let U := ThreeCut.Model.system e
    ∃ (c : SignCocycle U) (b : SignCocycle c.system),
      IsMildlyMixing U.koopmanZeroRep ∧ IsMildlyMixing c.system.koopmanZeroRep ∧
      IsMildlyMixing b.system.koopmanZeroRep ∧
      U.IsSupportGenerated (freeUltrafilters Z) ∧
      ¬ c.system.IsSupportGenerated (freeUltrafilters Z) ∧
      c.system.InSupportClosure (freeUltrafilters Z) ∧
      b.system.IsSupportGenerated (freeUltrafilters Z) ∧
      AvoidsThree U ∧ AvoidsThree c.system ∧ AvoidsThree b.system := by
  intro U
  let d := ThreeCut.Model.data e
  obtain ⟨h₁,h₂,c,b,_,hc,hb,h₃,h₄,h₅,_⟩ := d.theorem5_2
  exact ⟨c,b,h₁,hc,hb,h₂,h₅,h₄,h₃,chain d c b hc hb⟩

end
end LightMixing.Exchange
end
