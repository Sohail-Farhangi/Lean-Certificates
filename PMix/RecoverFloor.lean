module

public import PMix.ChainFactors
public import PMix.EventSum
public import PMix.FloorMotion

/-! # Reconstructing event vectors from shifted bottom levels -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}

def copies (p q : ℕ) (I : Fin (n+2)) :=
    univ.sigma (fun J ↦ P.parts.occ p q J I)

def pieceAt (q a : ℕ) (b : Σ _ : Fin (n+2), ℕ) :=
    (P.level q).floorSet b.1 (b.2 + a)

theorem copy_lt (hp : p ≤ q) (ha : a < P.clock p I) {b : Σ _ : Fin (n+2), ℕ}
    (hb : b ∈ P.copies p q I) : b.2 + a < P.clock q b.1 :=
  (Nat.add_lt_add_left ha _).trans_le (P.parts.occ_embeds hp (mem_sigma.mp hb).2).1

theorem piece_cover (hp : p ≤ q) (ha : a < P.clock p I) :
    (P.level p).floorSet I a = ⋃ b ∈ P.copies p q I, P.pieceAt q a b := by
  apply Set.Subset.antisymm
  · intro t ht
    have ht' := (P.level p).path.level_base (even_valid _) (P.level p).cut I a ht
    obtain ⟨J,v,hv,hx⟩ := (P.level q).path.reach (even_valid _) (P.level q).cut ht'
    obtain ⟨u,rfl,he⟩ := P.parts.recognize (I:=I) (J:=J) hp ha hv hx ht
    exact Set.mem_iUnion₂.mpr ⟨⟨J,u⟩,mem_sigma.mpr ⟨mem_univ _,P.parts.embeds_occ he⟩,hx⟩
  exact Set.iUnion₂_subset fun b hb ↦ (P.parts.occ_embeds hp (mem_sigma.mp hb).2).2 a ha

theorem piece_disjoint (hp : p ≤ q) (ha : a < P.clock p I) :
    ∀ b ∈ P.copies p q I, ∀ c ∈ P.copies p q I, b ≠ c →
      Disjoint (P.pieceAt q a b) (P.pieceAt q a c) := by
  rintro ⟨J,u⟩ hu ⟨L,v⟩ hv hn
  refine (P.level q).path.level_disjoint (even_valid _) (P.level q).cut
    (P.copy_lt hp ha hu) (P.copy_lt hp ha hv) ?_
  intro he
  change (J,u+a) = (L,v+a) at he
  obtain ⟨rfl,hh⟩ := Prod.mk.inj he
  obtain rfl := Nat.add_right_cancel hh
  exact hn rfl

theorem recover (hp : p ≤ q) (ha : a < P.clock p I) :
    event ((P.level p).floorSet I a) =
      ∑ J, ∑ u ∈ P.parts.occ p q J I, rep (evenOrder n) P.norm (up (u+a))
        (event ((P.level q).floorSet J 0)) := by
  rw [P.piece_cover hp ha,event_sum _ (P.pieceAt q a)
    (fun b hb ↦ (P.level q).floor_meas (P.copy_lt hp ha hb)) (P.piece_disjoint hp ha)]
  unfold copies
  rw [sum_sigma]
  refine sum_congr rfl fun J _ ↦ sum_congr rfl fun u hu ↦ ?_
  exact ((P.level q).move P.norm (P.copy_lt hp ha
    (b:=⟨J,u⟩) (mem_sigma.mpr ⟨mem_univ _,hu⟩))).symm

end PMix.Reversal.Chain
