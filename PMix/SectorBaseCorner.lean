module

public import PMix.SectorEdges

/-! # Moving an arbitrary point to any base corner -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}



theorem shift_inside (he : 0 < e) (x : ℝ) : ∃ b : K, x + (b:ℝ) ∈ Ico 0 (e:ℝ) := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show -x < (e:ℝ) - x by
    linarith [show (0:ℝ) < e from he])
  refine ⟨⟨q,SubfieldClass.ratCast_mem K q⟩,?_⟩
  change x + (q:ℝ) ∈ Ico _ _
  exact ⟨by linarith,by linarith⟩

namespace Board
variable (B : Board e n)

theorem right_inside {i : Fin (n+1)} {x : ℝ} (h : x ∈ Ico 0 (B.w i)) :
    B.R i + x ∈ Ico 0 B.W :=
  ⟨add_nonneg (B.baseR _).1 h.1,(add_lt_add_right h.2 _).trans_le (B.baseR _).2⟩

theorem band_base {y : ℝ} (hy : y ∈ Ico 0 (e:ℝ)) : y ∈ Ico (-(e:ℝ)) (e:ℝ) :=
  ⟨(neg_nonpos.mpr (hy.1.trans hy.2.le)).trans hy.1,hy.2⟩

end Board

namespace Chart
variable {B : Board e n} (C : Chart B H V)

theorem base_corner (z : X) (i : Fin (n+1)) :
    ∃ (a b : K) (x y : ℝ), x ∈ Ico 0 (e:ℝ) ∧ y ∈ Ico 0 (e:ℝ) ∧
      H.shift a (V.shift b z) = C.put (B.L i + x) y := by
  obtain ⟨j,u,v,hu,_,rfl⟩ := C.full z
  let p := B.L j + u
  obtain ⟨a,ha⟩ := shift_inside B.epos (p - B.L i)
  obtain ⟨b,hb⟩ := shift_inside B.epos v
  have he : p + (a:ℝ) = B.L i + (p - B.L i + a) := by ring
  have hg := B.inside hu
  have hg' : p + (a:ℝ) ∈ Ico 0 B.W := he.symm ▸ B.inside (B.short ha i)
  refine ⟨a,b,_,_,ha,hb,?_⟩
  rw [C.up _ hg,C.flat _ _ _ hg hg' (Board.band_base hb)]
  exact congrArg (fun x ↦ C.put x (v+b)) he

end Chart
end PMix.Sectors
