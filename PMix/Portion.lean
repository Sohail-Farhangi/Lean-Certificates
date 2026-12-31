module

public import PMix.Refines

/-! # A uniform fraction of each cell returns near itself -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree Matrix Set MeasureTheory
open scoped Matrix
namespace PMix.Reversal.Stage

variable {n : ℕ} {h g y x : Row (n+2)} {δ σ C : ℝ}
  (U : Stage x h σ) (V : Stage x g σ) (W : Stage x y σ)

theorem inside_size (hx : Normalized x) (hd : Direction δ h)
    (hw : Direction δ y) (hδ : 0 < δ) (hs : 0 < σ) (hC : 0 < C)
    (hup : total y ≤ C * total h) (i j : Fin (n+2)) :
    δ * σ / C * U.width i ≤ W.width j := by
  have hm := W.mass_pair hx hd hw hδ hs hC hup i j
  have he : h i * U.width i ≤ 1 := by
    apply le_trans _ (U.area hx).le
    exact Finset.single_le_sum (f := fun a ↦ h a * U.width a)
      (fun a _ ↦ mul_nonneg (hd.nonneg a) (U.positive a).le) (Finset.mem_univ _)
  apply (mul_le_mul_of_nonneg_right hm (U.positive i).le).trans
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (W.positive j).le he

theorem in_near (hs : base W.width ⊆ piece (reversal (n+1)).top V.width 0)
    (j : Fin (n+2)) {m : ℕ} (hm : m < (itinerary V.word 0).length) :
    W.floorSet j m ⊆ V.floorSet 0 m ∩
      nearSet (exchange (evenOrder n) x) (itinerary W.word j).length (total V.width) := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨ht₁,_,he,ht₂,_⟩ := (W.path.tower (even_valid _) W.cut ht).1
  refine ⟨⟨_,hs ht₁,rfl⟩,?_⟩
  change dist ((exchange (evenOrder n) x)^[(itinerary W.word j).length]
    (((evenRows n).iet x)^[m] t)) (((evenRows n).iet x)^[m] t) ≤ total V.width
  rw [← even_iet,← Function.iterate_add_apply,add_comm _ m,
    Function.iterate_add_apply,he,Real.dist_eq,
    V.path.shift (even_valid _) V.cut (hs ht₁) (hs ht₂) hm.le,abs_le]
  have ha := hs ht₁
  have hb := hs ht₂
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,V.le_total 0]

def near_tiles (hx : Normalized x) (hd : Direction δ h) (hg : Direction δ g)
    (hw : Direction δ y) (hδ : 0 < δ) (hs : 0 < σ) (hC : 0 < C)
    (hup : total y ≤ C * total h) (hlo : total g ≤ σ * (δ * total y))
    (hf : U.Refines V) (j : Fin (n+2)) :
    Tiles (nearSet (exchange (evenOrder n) x) (itinerary W.word j).length (total V.width))
      (δ * σ / C) (total U.width) := by
  have hfit := V.fits W hx hg hw hs hlo
  apply U.tiles hx
  intro i k hk
  obtain ⟨m,hm,hsub⟩ := U.has_piece V hf i 0 k hk
  have hl := V.path.nested (even_valid _) V.cut W.path W.cut hfit j
  refine (U.inside_size W hx hd hw hδ hs hC hup i j).trans ?_
  rw [← W.mass hx (hm.trans_le hl)]
  exact measureReal_mono ((V.in_near W hfit j hm).trans
    (inter_subset_inter hsub (Subset.refl _)))

end PMix.Reversal.Stage
