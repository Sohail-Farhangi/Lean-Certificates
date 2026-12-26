module

public import IET.LocalInduced
public import IET.LocalCutoff

/-!
# Genuine disjoint partial towers from compact-interior chart data
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Compress IET.Return
open scoped Topology Function

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι}
  {r : ι → ℝ} {ε : ℝ} {q : ℕ}

/-- Every regular finite iterate is one-to-one on its regular set. -/
theorem regular_injective (h : IntervalModel 0 1 uniform T) {x y : ℝ} {l : ℕ}
    (hx : ∀ k < l, Regular 0 1 T (T^[k] x))
    (hy : ∀ k < l, Regular 0 1 T (T^[k] y))
    (he : T^[l] x = T^[l] y) : x = y := by
  induction l with
  | zero => exact he
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at he
    exact ih (fun k hk => hx k (by omega)) (fun k hk => hy k (by omega))
      (h.injective_regular (hx _ (by omega)) (hy _ (by omega)) he)

/-- The exact point-set image can acquire no additional preimage
of positive measure from exceptional points. -/
theorem ae_preimage_image (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    {B : Set ℝ} {l : ℕ} (hb : ∀ x ∈ B, ∀ k < l, Regular 0 1 T (T^[k] x)) :
    T^[l] ⁻¹' (T^[l] '' B) =ᵐ[uniform] B := by
  have ht (k : ℕ) := (h.preserves.iterate k).quasiMeasurePreserving.ae
    (ho.regular_ae uniform_mem)
  filter_upwards [ae_all_iff.mpr ht] with x hx
  apply propext
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [← regular_injective h (hb y hy) (fun k _ => hx k) he]
  · exact fun h' => ⟨x,h',rfl⟩

namespace Approx

variable (V : Approx T L r ε)

def floorSet (D : Set ℝ) (l : ℕ) := T^[l] '' (V.B.coord '' D)

/-- A reference level is a translated affine image of a core. -/
theorem floor_core (i : ι) {l : ℕ} (hl : l ≤ V.h i) :
    ∃ b, V.floorSet (L.core i ε) l = Local.affine V.B.a b '' L.core i ε := by
  obtain ⟨c,hc⟩ := (V.good i).level l hl
  refine ⟨V.B.u+c,?_⟩
  rw [floorSet, image_image]
  apply Set.image_congr
  intro z hz
  rw [hc z hz]
  unfold Base.coord Local.affine
  ring

theorem floor_core_meas (i : ι) {l : ℕ} (hl : l ≤ V.h i) :
    MeasurableSet (V.floorSet (L.core i ε) l) := by
  obtain ⟨b,hb⟩ := V.floor_core i hl
  rw [hb]
  exact (Local.affine_measurable V.B.pos b).measurableSet_image.mpr measurableSet_Ioo

theorem floor_good_meas {l : ℕ} (hl : ∀ i, l ≤ V.h i) :
    MeasurableSet (V.floorSet (L.good ε) l) := by
  rw [floorSet, Layout.good, image_iUnion, image_iUnion]
  exact MeasurableSet.iUnion fun i => V.floor_core_meas i (hl i)

theorem disjoint_floors (h : IntervalModel 0 1 uniform T)
    (hq : ∀ i, q ≤ V.h i) {D : Set ℝ} (hd : D ⊆ L.good ε) :
    Pairwise (Disjoint on (fun l : Fin q => V.floorSet D l.val)) := by
  intro l k hne
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hd hx)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hd hy)
  have he' := Prefix.disjoint h ((V.good j).first y hj).toPrefix ((V.good i).first x hi).toPrefix
    (k.isLt.trans_le (hq j)) (l.isLt.trans_le (hq i)) he
  exact hne (Fin.ext he'.2.symm)

theorem floor_piece (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    (hε : 0 < ε) {l : ℕ} (hl : ∀ i, l ≤ V.h i)
    {D : Set ℝ} (hd : D ⊆ L.good ε) (hm : MeasurableSet D)
    (he : MeasurableSet (V.floorSet D l)) :
    Local.Piece uniform uniform V.B.a D (T^[l] ∘ V.B.coord) (V.floorSet D l) := by
  have hsub := hd.trans (L.good_sub hε.le)
  have hto : MapsTo V.B.coord D (Ioo (0:ℝ) 1) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hd hz)
    exact Ioo_subset_Ioo V.B.lo V.B.hi (((V.good i).first z hi).start)
  have hp : Local.Piece uniform uniform V.B.a D V.B.coord (V.B.coord '' D) :=
    Local.Piece.affine V.B.pos hm hsub hto
  apply hp.move (h.preserves.iterate l) he
  apply ae_preimage_image h ho
  rintro _ ⟨z,hz,rfl⟩ k hk
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hd hz)
  exact ((V.good i).first z hi).reg k (hk.trans_le (hl i))

def partialTower (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    (hε : 0 < ε) (q : ℕ) (hq : ∀ i, q ≤ V.h i) :
    Local.Tower uniform uniform where
  q := q
  a := V.B.a
  pos := V.B.pos
  good := L.good ε
  view l := T^[l.val] ∘ V.B.coord
  level l := V.floorSet (L.good ε) l.val
  piece l := V.floor_piece h ho hε (fun i => l.isLt.le.trans (hq i)) Subset.rfl
    (L.good_meas ε) (V.floor_good_meas (fun i => l.isLt.le.trans (hq i)))
  disjoint := V.disjoint_floors h hq Subset.rfl

def reference (h : IntervalModel 0 1 uniform T) (ho : Ordinary 0 1 T)
    (hε : 0 < ε) (hq : ∀ i, q ≤ V.h i) (i : ι) :
    Local.Reference (V.partialTower h ho hε q hq) where
  base := L.core i ε
  meas := measurableSet_Ioo
  sub := subset_iUnion (fun j => L.core j ε) i
  part l := V.floorSet (L.core i ε) l.val
  piece l := V.floor_piece h ho hε (fun j => l.isLt.le.trans (hq j))
    (subset_iUnion (fun j => L.core j ε) i) measurableSet_Ioo
    (V.floor_core_meas i (l.isLt.le.trans (hq i)))
  disjoint := V.disjoint_floors h hq (subset_iUnion (fun j => L.core j ε) i)

end Approx

end IET.Chart

end
