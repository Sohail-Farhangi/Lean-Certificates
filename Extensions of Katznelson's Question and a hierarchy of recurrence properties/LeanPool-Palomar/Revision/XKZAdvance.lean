module
public import Revision.XKZStage
public import Revision.XKZColor

/-! Combine old and new parity by addition in Z/2Z. The total loss is
uniform in the finite window and never reaches the chosen budget. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

variable {ε : ℝ}

theorem advance (A : Stage ε) (K : ℕ) (hK : 2 ≤ K) :
    ∃ C : Stage ε, A.D ⊆ C.D ∧ Ruins C.D K := by
  obtain ⟨p,hp,hq,ha⟩ := A.periodChoice
  obtain ⟨L,hL,hε⟩ := A.reserve
  let d := 3*K
  let m := d + 1 + 2*((4*(2*d)+1)^2*L^2)
  have hm : (4*(2*d)+1)^2*L^2 ≤ m/2+1 := by dsimp [m]; omega
  have hmd : d < m := by dsimp [m]; omega
  let B := 2*((m*L:ℕ):ℤ)
  have hb : 0 < B := by
    have : 0 < m := by omega
    dsimp [B]; positivity
  let E := edges p B m d
  refine ⟨⟨A.D ∪ E,scale p B m,hp.trans_le (grow hp hb _),_,hε,?_⟩,
    subset_union_left,?_⟩
  · intro s
    obtain ⟨G,g,hg,hg',hgq,hga⟩ := A.works s
    obtain ⟨F,f,hf,hf',hfp,hfe,hfa⟩ := color hp hL hm hmd G
    refine ⟨F,fun x => g x + f x,hf.trans hg,?_,?_,?_⟩
    · have hh : ((G.card:ℝ)-F.card) * L ≤ 2*(s.card:ℝ) := by
        have h := hf'.trans (Nat.mul_le_mul_left 2 (card_le_card hg))
        have eq := (Nat.cast_sub (R:=ℝ) (card_le_card hf))
        rw [← eq]
        exact_mod_cast h
      have hz : (0:ℝ) < L := by exact_mod_cast hL
      have hl : (G.card:ℝ)-F.card ≤ 2/(L:ℝ)*s.card := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hz]
        exact hh
      linarith
    · intro x a h
      have he : p ∣ a := (dvd_mul_right p ((2*B)^m)).trans h
      dsimp only
      rw [hgq _ _ (hq.trans he),hfp _ _ h]
    · intro x hx a h
      dsimp only
      rcases mem_union.mp h with h|h
      · rw [hga x (hf hx) a h,hfa _ hx _ (ha a h),add_right_comm]
      · rw [hgq x a (hq.trans (divided h)),hfe x hx a h,add_assoc]
  · intro c
    obtain ⟨x,y,h,e⟩ := ruin (p:=p) (B:=B) hK (le_refl d) hmd c
    exact ⟨x,y,mem_union_right A.D h,e⟩

end Katznelson.Correspondence.Kriz
end
