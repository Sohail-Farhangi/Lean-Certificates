module
public import Katznelson.BiasSpan
public import Katznelson.BiasShort

/-! A translating injection for one nonzero relation, retaining every independent phase coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype G]
  [Fintype I] [DecidableEq I]

abbrev Samples (I : Type) (p : ℕ) (G : Type) := I → ZMod p × G

def fst (a : Samples I p G) (i : I) := (a i).1

theorem one_relation {v : I → ℤ} (hv : v ≠ 0) (hs : length v < p)
    (A : Finset (Samples I p G)) (h : ∀ a ∈ A, span v (fst a) = 0) :
    A.card * p ≤ Fintype.card (Samples I p G) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hc : (v i : ZMod p) ≠ 0 := short_cast hi hs
  let encode (z : A × ZMod p) : Samples I p G := z.1.val + Pi.single i (z.2,0)
  have eq (z : A × ZMod p) : span v (fst (encode z)) = (v i : ZMod p) * z.2 := by
    have hh := span_shift v z.1.val i z.2
    change span v (fst (encode z)) = span v (fst z.1.val) + v i • z.2 at hh
    rw [h _ z.1.property,zero_add,zsmul_eq_mul] at hh
    exact hh
  have inj : Function.Injective encode := by
    rintro ⟨⟨a,ha⟩,x⟩ ⟨⟨b,hb⟩,y⟩ he
    have e := congrArg (fun g => span v (fst g)) he
    simp only [eq] at e
    have hi : x = y := mul_left_cancel₀ hc e
    subst y
    have hz : a = b := add_right_cancel (show a + Pi.single i (x,0) = b + Pi.single i (x,0)
      from he)
    subst b
    rfl
  simpa [Fintype.card_prod,ZMod.card] using Fintype.card_le_of_injective _ inj

end Katznelson.Channels
end
