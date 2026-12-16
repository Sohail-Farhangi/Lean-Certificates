module
public import Katznelson.Gaps
public import Katznelson.Intersect
public import Katznelson.Folner
public import Katznelson.Statements

/-! Bohr-recurrent exceptional sets of zero upper Banach density. -/
@[expose] public section
noncomputable section
namespace Katznelson

theorem Positive.mono {D E : Set ℤ} (h : Positive D) (hsub : D ⊆ E) : Positive E := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,fun N => ?_⟩
  obtain ⟨m,hm,a,ha⟩ := h N
  refine ⟨m,hm,a,ha.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro i hi
  exact mem_offsets.mpr ⟨(mem_offsets.mp hi).1,hsub (mem_offsets.mp hi).2⟩

def ExceptionalWord : Prop :=
  ∃ y : Bits, UniformWord y ∧ GapFour (Ones y) ∧
    (∀ B : Box, ¬ B.region ⊆ Diff (Ones y)) ∧
    (∀ B : Box, Bohr (positivePart (B.region \ Diff (Ones y)))) ∧
    ∃ B : Box, ¬ Positive (B.region \ Diff (Ones y)) ∧
      ¬ Positive (Int.ofNat '' positivePart (B.region \ Diff (Ones y)))

/-- Section 13: the binary witness in Theorem A suffices. -/
theorem exceptional_of_four (h : FourTranslates) : ExceptionalWord := by
  obtain ⟨R,Y,_,_,hR,_,h4,hav⟩ := h
  obtain ⟨y⟩ := Y.ne.to_subtype
  have hg := Y.gap y h4
  have hb (B : Box) := hR.inside B (fun _ hn hp => Y.avoid_diff y hav hn hp)
  refine ⟨y.val,Y.uniform_word y,hg,fun B hs => ?_,hb,?_⟩
  · obtain ⟨n,⟨_,hn,hd⟩,_⟩ := (hb B).exists_pos
    exact hd (hs hn)
  obtain ⟨B,hB⟩ := folner hg.positive
  refine ⟨B,hB,fun hp => hB (hp.mono ?_)⟩
  rintro _ ⟨n,hn,rfl⟩
  exact hn.2

end Katznelson
end
