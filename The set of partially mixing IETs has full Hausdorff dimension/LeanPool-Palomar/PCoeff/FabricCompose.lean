module

public import PCoeff.FabricMeasure
public import PMix.ZipObservations

/-! # Composition for returns with reciprocal scales -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

variable {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {c h : ℝ}
  {l : List (Arrow (Fin k))} {q : Rows (Fin k)} {w : Fin k → ℝ}

open scoped Matrix
variable {B T U : Sheet k}


namespace Sheet
abbrev Pair (C : Sheet k) := C.Points × C.Points
end Sheet

abbrev Turn (B T : Sheet k) (c : ℝ) := Route B T c c⁻¹

namespace Route
open Matrix
variable {a : ℝ}

theorem identity (B : Sheet k) : Turn B B 1 := by
  refine ⟨one_pos,by simp,[],Walk.nil _,?_,?_⟩
  · rw [one_smul]
    exact ⟨B.pos,rfl⟩
  simp [product]

theorem comp (F : Turn B T c) (G : Turn T U a) : Turn B U (c*a) := by
  obtain ⟨l,hl,hx,hy⟩ := F.path
  obtain ⟨m,hm,hw,hr⟩ := G.path
  have hp := mul_pos F.pos G.pos
  refine ⟨hp,inv_pos.mpr hp,l++m,hl.append hm,?_,?_⟩
  · apply (hl.append hm).width_iff.mpr
    refine ⟨fun i ↦ mul_pos hp (U.pos i),?_⟩
    rw [(hl.width_iff.mp hx).2,(hm.width_iff.mp hw).2,product_append,← mulVec_mulVec,
      ← smul_smul,← mulVec_smul]
  rw [hy,hr,product_append,← mulVec_mulVec,mul_inv,← smul_smul,← mulVec_smul]

abbrev unwrap (B T : Sheet k) (c : ℝ) := back B T c c⁻¹

theorem unit (B : Sheet k) (p : B.Points) : unwrap B B 1 p = p := by
  rw [unwrap,formula,one_mul,inv_one,one_mul]
  exact B.put_inside p

theorem enters (F : Route B T c h) {x : ℝ} (hx : x ∈ Ico 0 T.W) : c*x ∈ Ico 0 B.W := by
  obtain ⟨l,hl,hw,_⟩ := F.path
  obtain ⟨i,hi⟩ := T.valid.top_cover (x := T.w) hx
  exact hl.base_subset B.valid hw
    (piece_subset_base T.valid.1 (fun j ↦ (T.valid.2.2 j).1) (hl.width_iff.mp hw).1 i
      ((piece_smul F.pos).mpr hi))

theorem compose (B T U : Sheet k) (F : Turn B T c) (G : Turn T U a) (p : U.Points) :
    unwrap B T c (unwrap T U a p) = unwrap B U (c*a) p := by
  have hx := piece_subset_base U.valid.1 (fun i ↦ (U.valid.2.2 i).1) U.pos _ (U.in_piece p)
  rw [unwrap,unwrap,formula (B:=T) (T:=U),F.on_put (G.enters hx),unwrap,formula,mul_inv,mul_assoc,mul_assoc]

end Route

end Fabric

end PMix.Fixed
