module

public import PMix.Subfloor
public import PMix.StageTiles
public import PMix.AtlasStage

/-! # Positive refinements at every consecutive pair of selected stages -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Tree Matrix Set
open scoped Matrix
namespace PMix.Reversal.Stage

variable {n : ℕ} {h g x : Row (n+2)} {σ : ℝ} (U : Stage x h σ) (V : Stage x g σ)

def Refines : Prop :=
  ∃ v, V.word = U.word ++ v ∧ Walk (reversal (n+1)) v (reversal (n+1)) ∧
    ∀ i j, 0 < product ℝ v i j

theorem has_piece (hf : U.Refines V) (i j : Fin (n+2))
    (k : ℕ) (hk : k < (itinerary U.word i).length) :
    ∃ m < (itinerary V.word j).length, V.floorSet j m ⊆ U.floorSet i k := by
  obtain ⟨v,hw,hv,hpos⟩ := hf
  have hm : Widths v U.width V.width := by
    apply hv.width_iff.mpr
    refine ⟨V.positive,?_⟩
    apply Matrix.mulVec_injective_of_isUnit (U.path.product_isUnit ℝ)
    rw [← (U.path.width_iff.mp U.cut).2,mulVec_mulVec,← product_append,← hw]
    exact (V.path.width_iff.mp V.cut).2
  rw [hw]
  exact U.path.subfloor (even_valid _) U.cut hv hm (hpos i j) hk

end PMix.Reversal.Stage

namespace PMix.Reversal.Atlas

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m)

theorem refines (b : ℕ) : (U.stage ω b).Refines (U.stage ω (b+1)) := by
  refine ⟨U.path [ω b],?_,U.path_walk _,?_⟩
  · change U.route ω (b+1) = U.route ω b ++ U.path [ω b]
    simp only [route,word,path,List.flatMap_append,List.append_assoc]
  intro i j
  rw [U.path_matrix,multiply,List.map_singleton,List.prod_singleton]
  exact zero_lt_one.trans_le (U.M.grouped_positive U.hd (U.L.label (ω b)) i j)

end PMix.Reversal.Atlas
