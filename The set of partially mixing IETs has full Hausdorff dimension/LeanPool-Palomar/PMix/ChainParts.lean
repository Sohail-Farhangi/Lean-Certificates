module

public import PMix.Partitions

/-! # Connecting a regular Rauzy chain to the partition calculus -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Rauzy PMix.Window PMix.Columns Matrix
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)

theorem link {p q : ℕ} (h : p ≤ q) :
    ∃ v, (P.level q).word = (P.level p).word ++ v ∧
      Walk (reversal (n+1)) v (reversal (n+1)) := by
  induction q, h using Nat.le_induction with
  | base => exact ⟨[],(List.append_nil _).symm,.nil _⟩
  | succ q _ ih =>
    obtain ⟨v,he,hv⟩ := ih
    obtain ⟨u,he',hu,_⟩ := P.refine_next q
    exact ⟨v ++ u,by rw [he',he,List.append_assoc],hv.append hu⟩

def parts : Partitions (Fin (n+2)) where
  h := P.clock
  pos := fun _ _ ↦ itinerary_pos _ _
  floor := fun p ↦ (P.level p).floorSet
  occupied := by
    intro p I u hu
    have hp := (P.level p).positive I
    rw [← (P.level p).mass P.norm hu] at hp
    by_contra! he
    rw [he] at hp
    simp at hp
  unique := by
    intro p I u J v hu hv b hb hb'
    by_contra he
    have hd := (P.level p).path.level_disjoint (even_valid _) (P.level p).cut hu hv
      (show (I,u) ≠ (J,v) from fun h ↦ he (Prod.mk.inj h))
    exact Set.disjoint_left.mp hd hb hb'
  span := by
    intro p q hh J m hm
    obtain ⟨v,he,hv⟩ := P.link hh
    let U := P.level p
    let V := P.level q
    have hw : Widths v U.width V.width := by
      apply hv.width_iff.mpr
      refine ⟨V.positive,?_⟩
      apply Matrix.mulVec_injective_of_isUnit (U.path.product_isUnit ℝ)
      change V.word = U.word ++ v at he
      rw [← (U.path.width_iff.mp U.cut).2,mulVec_mulVec,← product_append,← he]
      exact (V.path.width_iff.mp V.cut).2
    unfold clock at hm ⊢
    rw [he] at hm ⊢
    exact U.path.full_block (even_valid _) U.cut hv hw hm

end PMix.Reversal.Chain
