module

public import PMix.LimitPrevious

/-! # Interior marker geometry for every cluster roof -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}


theorem limit_room (hU : Favorable U.M)
    (r : Regular D δ U.family.initialHeight ω) {x : Row (n+2)}
    (hx : MapClusterPt x atTop
      (fun b ↦ unitHeight (height U.family.A U.family.initialHeight ω b))) :
    ∃ a d, Vertices x a ∧ Roof.Room (n+2) a d := by
  obtain ⟨i,p,hp,rfl⟩ := r.previous hx
  obtain ⟨w,hw,he⟩ := U.ends i
  have hm : product ℝ (U.path [i]) = U.family.A i := by
    rw [U.path_matrix]
    simp [multiply]
  rw [← hm,he,product_append,← vecMul_vecMul]
  exact hU.rise _ (Roof.pull hw.positiveColumns hp)

end PMix.Reversal.Atlas
