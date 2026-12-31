module

public import PCoeff.FabricBands
public import PMix.SlideFloor
public import PMix.SlideTransport
public import PMix.SlideSync

/-! # Exact return floors and their synchronized heights -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet n)


variable {l : List (Arrow (Fin n))}
    {i : Fin n} {k : ℕ}

theorem floor_read (hc : 0 < c) (hl : Walk C.row l D.row)
    (hw : Widths l C.w (c • D.w)) (p : D.Points) (hi : D.label p = i)
    (hk : k < (itinerary l i).length)
    (hy : c⁻¹*D.ht p - spanLen ((itinerary l i).take k) C.r ∈ Ico 0
      (C.r (itinerary l i)[k])) :
    C.label (unwrap C D c p) = (itinerary l i)[k] ∧
    C.read (unwrap C D c p) =
      ((C.row.iet C.w)^[k] (c * (D.read p).1),
        c⁻¹*D.ht p - spanLen ((itinerary l i).take k) C.r) := by
  have hp := (piece_smul hc).mpr (D.in_piece p)
  change p.val.1.val.1 = i at hi
  rw [hi] at hp
  have hv := C.valid
  have hx := (hl.excursion hv hw hp).labels k hk
  have he : C.read (unwrap C D c p) =
      ((C.row.iet C.w)^[k] (c * (D.read p).1),
        c⁻¹*D.ht p - spanLen ((itinerary l i).take k) C.r) := by
    rw [unwrap,formula,← C.recover hx hy,← travel (B:=C) (T:=D) hl hw hp k hk.le,add_sub_cancel]
    rfl
  refine ⟨?_,he⟩
  have hu := C.in_piece (unwrap C D c p)
  rw [he] at hu
  exact piece_unique C.pos hu hx (hv.2.2 _).1 (hv.2.2 _).1

theorem iter_diff (hl : Walk C.row l D.row)
    {w : Fin n → ℝ} (hw : Widths l C.w w)
    {u v : ℝ} (hu : u ∈ piece D.row.top w i)
    (hv : v ∈ piece D.row.top w i)
    (hk : k ≤ (itinerary l i).length) :
    (C.row.iet C.w)^[k] u - (C.row.iet C.w)^[k] v = u-v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := C.valid
    have hs : k < (itinerary l i).length := hk
    have hx := (hl.excursion hp hw hu).labels k hs
    have hy := (hl.excursion hp hw hv).labels k hs
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hp.iet_apply C.pos hx,
      hp.iet_apply C.pos hy,add_sub_add_right_eq_sub,ih hs.le]

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet n)


variable {l : List (Arrow (Fin n))}
    {i : Fin n} {k : ℕ}

variable (F : Turn C D c)
include F

variable {m : Measure C.Points}

theorem transport_back (m : Measure C.Points) : MeasurePreserving (unwrap C D c)
    (m.map (F.invert C D).symm) m := by
  refine ⟨Route.measurable,?_⟩
  rw [Measure.map_map (Route.measurable) (F.invert C D).symm.measurable]
  have he : unwrap C D c ∘ (F.invert C D).symm = id :=
    funext fun x ↦ (F.invert C D).apply_symm_apply x
  rw [he,Measure.map_id]

theorem transport (h : C.Invariant m) : D.Invariant (m.map (F.invert C D).symm) := by
  intro t
  let E := F.invert C D
  have he : D.V.move t ∘ E.symm = E.symm ∘ C.V.move (c⁻¹ * t) := by
    funext x
    apply E.injective
    rw [Function.comp_apply,Function.comp_apply,E.apply_symm_apply]
    exact (F.vertical t (E.symm x)).trans
      (congrArg (C.V.move (c⁻¹*t)) (E.apply_symm_apply x))
  refine ⟨D.vertical_meas t,?_⟩
  rw [Measure.map_map (D.vertical_meas t) E.symm.measurable,he,
    ← Measure.map_map E.symm.measurable (C.vertical_meas _),(h _).map_eq]

end Route
end PMix.Fixed.Fabric
end

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet n)


variable {l : List (Arrow (Fin n))}
    {i : Fin n} {k : ℕ}

variable (F : Turn C D c)
include F

theorem synchronized {p q : D.Points} (hlb : D.label p = D.label q)
    (ht : D.ht p = D.ht q) :
    C.label (unwrap C D c p) = C.label (unwrap C D c q) ∧
    C.ht (unwrap C D c p) = C.ht (unwrap C D c q) ∧
    (C.read (unwrap C D c p)).1 - (C.read (unwrap C D c q)).1 =
      c*((D.read p).1-(D.read q).1) := by
  obtain ⟨l,hl,hw,hr⟩ := F.height_path
  have hs : c⁻¹ * D.ht p ∈ Ico 0 (spanLen (itinerary l (D.label p)) C.r) := by
    rw [word_height,← hr]
    exact ⟨mul_nonneg (inv_pos.mpr F.pos).le (D.ht_in p).1,
      mul_lt_mul_of_pos_left (D.ht_in p).2 (inv_pos.mpr F.pos)⟩
  obtain ⟨k,hk,hy⟩ := PMix.Zip.Return.slice _ _ hs
  obtain ⟨ha,hu⟩ := floor_read C D F.pos hl hw p rfl hk hy
  obtain ⟨hb,hv⟩ := floor_read C D F.pos hl hw q hlb.symm hk (by rw [← ht]; exact hy)
  refine ⟨ha.trans hb.symm,?_,?_⟩
  · change (C.read _).2 = (C.read _).2
    rw [hu,hv,ht]
  have hp : (D.read p).1 ∈ piece D.row.top D.w (D.label p) := D.in_piece p
  have hq : (D.read q).1 ∈ piece D.row.top D.w (D.label p) := by
    rw [hlb]
    exact D.in_piece q
  rw [hu,hv,mul_sub]
  exact iter_diff C D hl hw ((piece_smul F.pos).mpr hp) ((piece_smul F.pos).mpr hq) hk.le

theorem back_layer {E : Set C.Points} (he : C.Layer E) : D.Layer (unwrap C D c ⁻¹' E) := by
  intro p q hl ht
  have hh := F.synchronized C D hl ht
  exact he _ _ hh.1 hh.2.1

end Route
end PMix.Fixed.Fabric
end
