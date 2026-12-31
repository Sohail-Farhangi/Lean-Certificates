module

public import PMix.TilePlane
public import PMix.ZipLocate

/-! # Uniqueness on the exact half-open phase space -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

namespace Return
variable (C : B.Rows) (D : T.Rows)


variable (F : Return B T c)
include F

theorem inj : Function.Injective (unwrap C D c) := by
  obtain ⟨l,hl,hx,hy⟩ := F.path
  have hw : Widths l B.w (c • T.w) :=
    hl.width_iff.mpr ⟨fun i ↦ mul_pos F.pos (T.pos i),hx⟩
  intro p q he
  obtain ⟨i,k,hk,hu,ha⟩ := locate C D F.pos hl hw hy p
  obtain ⟨j,m,hm,hv,hb⟩ := locate C D F.pos hl hw hy q
  rw [he,hb,Prod.mk.injEq] at ha
  have hp := reversal_valid n
  have hs := piece_subset_base hp.1 (fun a ↦ (hp.2.2 a).1) (hl.width_iff.mp hw).1
  have hd := hl.base_subset hp hw
  have ht := hp.iet_mapsTo hw.positive
  have hg := (hl.tiling hp hw _).mp (ht.iterate k (hd (hs i hu)))
  have hij : (i,k) = (j,m) := hg.unique
    ⟨hk,_,hu,rfl⟩ ⟨hm,_,hv,ha.1⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hij
  apply D.read_inj
  exact Prod.ext (mul_left_cancel₀ F.pos.ne'
    ((hp.iet_injOn hw.positive).iterate ht _ (hd (hs i hu)) (hd (hs i hv)) ha.1.symm))
    (mul_left_cancel₀ (inv_ne_zero F.pos.ne') (sub_left_inj.mp ha.2.symm))

theorem onto : Function.Surjective (unwrap C D c) := by
  obtain ⟨l,hl,hx,_⟩ := F.path
  have hw : Widths l B.w (c • T.w) :=
    hl.width_iff.mpr ⟨fun i ↦ mul_pos F.pos (T.pos i),hx⟩
  intro p
  have hp := reversal_valid n
  have hs {w : Fin (n+1) → ℝ} := piece_subset_base (x := w) hp.1 (fun a ↦ (hp.2.2 a).1)
  obtain ⟨i,k,hk,u,hu,he⟩ := hl.reach hp hw (hs B.pos _ (in_piece C p))
  have hc := F.pos.ne'
  have h : c⁻¹*u ∈ Ico 0 T.W := by
    rw [← row_width D]
    apply hs T.pos i
    rw [← piece_smul F.pos,mul_inv_cancel_left₀ hc]
    exact hu
  refine ⟨D.put (c⁻¹*u)
    (c*(spanLen ((itinerary l i).take k) B.r + (C.read p).2)),?_⟩
  rw [F.on_put C D h,mul_inv_cancel_left₀ hc,inv_mul_cancel_left₀ hc,
    travel C hl hw hu _ hk.le,he]
  exact C.put_inside p

end Return
end PMix.Zip
