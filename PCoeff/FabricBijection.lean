module

public import PCoeff.FabricLocate

/-! # Exact bijectivity of the recoding -/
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

namespace Route
variable (F : Route B T c h)

include F

theorem inj : Function.Injective (back B T c h) := by
  obtain ⟨l,hl,hw,hy⟩ := F.height_path
  intro p q he
  obtain ⟨i,k,hk,hu,ha⟩ := locate F.high F.pos hl hw hy p
  obtain ⟨j,m,hm,hv,hb⟩ := locate F.high F.pos hl hw hy q
  rw [he,hb,Prod.mk.injEq] at ha
  have hp := B.valid
  have hs := piece_subset_base T.valid.1 (fun a ↦ (T.valid.2.2 a).1) (hl.width_iff.mp hw).1
  have hd := hl.base_subset hp hw
  have ht := hp.iet_mapsTo hw.positive
  have hg := (hl.tiling hp hw _).mp (ht.iterate k (hd (hs i hu)))
  have hij : (i,k) = (j,m) := hg.unique
    ⟨hk,_,hu,rfl⟩ ⟨hm,_,hv,ha.1⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
  apply T.read_inj
  exact Prod.ext (mul_left_cancel₀ F.pos.ne'
    ((hp.iet_injOn hw.positive).iterate ht _ (hd (hs i hu)) (hd (hs i hv)) ha.1.symm))
    (mul_left_cancel₀ F.high.ne' (sub_left_inj.mp ha.2.symm))

theorem onto : Function.Surjective (back B T c h) := by
  obtain ⟨l,hl,hw,_⟩ := F.height_path
  intro p
  have hp := B.valid
  have hs {w : Fin k → ℝ} := piece_subset_base (x := w) hp.1 (fun a ↦ (hp.2.2 a).1)
  obtain ⟨i,k,hk,u,hu,he⟩ := hl.reach hp hw (hs B.pos _ (B.in_piece p))
  have hc := F.pos.ne'
  have hb : c⁻¹*u ∈ Ico 0 T.W := by
    change _ ∈ base T.w
    apply piece_subset_base T.valid.1 (fun j ↦ (T.valid.2.2 j).1) T.pos i
    rw [← piece_smul F.pos,mul_inv_cancel_left₀ hc]
    exact hu
  refine ⟨T.put (c⁻¹*u)
    (h⁻¹*(spanLen ((itinerary l i).take k) B.r + (B.read p).2)),?_⟩
  rw [F.on_put hb,mul_inv_cancel_left₀ hc,mul_inv_cancel_left₀ F.high.ne',
    travel hl hw hu _ hk.le,he]
  exact B.put_inside p


end Route

end Fabric

end PMix.Fixed
