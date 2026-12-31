module

public import PCoeff.Canopy

/-! # Borel vertical motion in the variable charts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.RoofMap PMix.Reversal.Figure
open scoped Matrix
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}


theorem Sheet.unique (B : Sheet n) {Q : List (Fin n)} (hn : Q.Nodup) (hf : ∀ i, i ∈ Q)
    (x : ℝ) (hx : x ∈ Ico 0 B.W) :
    ∃! i, x ∈ Ico (position Q B.w i) (position Q B.w i+B.w i) := by
  have ht : x ∈ Ico 0 (spanLen Q B.w) := by rw [spanLen_full hn hf]; exact hx
  obtain ⟨i,hi,hh⟩ := piece_exists hn ht
  exact ⟨i,hh,fun j hj ↦ piece_unique B.pos hj hh (hf j) hi⟩

namespace Canopy
variable (M : Canopy Ω n)

abbrev wcode (u : Ω) : Strip (M.w u) → Fin n × ℝ := Subtype.val

theorem split_at {c : Ω → Fin n → ℝ} (hc : ∀ i, Measurable (fun u ↦ c u i))
    {x : Ω → ℝ} (hx : Measurable x)
    (hu : ∀ u, ∃! i, x u ∈ Ico (c u i) (c u i + M.w u i))
    (p : ∀ u, Strip (M.w u))
    (he : ∀ u, x u = c u (p u).val.1 + (p u).val.2) : Coded M.wcode p := by
  have hs (u) : x u ∈ Ico (c u (p u).val.1) (c u (p u).val.1+M.w u (p u).val.1) := by
    rw [he]
    exact ⟨le_add_of_nonneg_right (p u).property.1,add_lt_add_right (p u).property.2 _⟩
  have hi : Measurable fun u ↦ (p u).val.1 := by
    refine measurable_to_countable' fun i ↦ ?_
    have hh : (fun u ↦ (p u).val.1) ⁻¹' {i} = {u | x u ∈ Ico (c u i) (c u i+M.w u i)} := by
      ext u
      exact ⟨fun h ↦ (show (p u).val.1 = i from h) ▸ hs u,
        fun h ↦ (hu u).unique (hs u) h⟩
    rw [hh]
    exact (measurableSet_le (hc i) hx).inter (measurableSet_lt hx ((hc i).add (M.widths i)))
  have hm : Measurable fun u ↦ (p u).val.2 := by
    rw [show (fun u ↦ (p u).val.2) = fun u ↦ x u - c u (p u).val.1 by
      funext u; rw [he,add_sub_cancel_left]]
    exact hx.sub (along hc hi)
  exact hi.prodMk hm

theorem code_top (p : ∀ u, Strip (M.w u)) :
    (Measurable fun u ↦ ((M.rows u).top (p u)).val) ↔ Coded M.wcode p := by
  constructor
  · intro hm
    exact M.split_at (M.ends M.row.top) hm
      (fun u ↦ (M.rows u).unique (M.rows u).valid.1 (fun i ↦ ((M.rows u).valid.2.2 i).1) _ ((M.rows u).top (p u)).property) p (fun _ ↦ rfl)
  intro h
  have hi : Measurable (fun u ↦ (p u).val.1) := Measurable.fst h
  exact (along (M.ends M.row.top) hi).add (Measurable.snd h)

theorem code_bottom (p : ∀ u, Strip (M.w u)) :
    (Measurable fun u ↦ ((M.rows u).bottom (p u)).val) ↔ Coded M.wcode p := by
  constructor
  · intro hm
    exact M.split_at (M.ends M.row.bottom) hm
      (fun u ↦ (M.rows u).unique (M.rows u).valid.2.1 (fun i ↦ ((M.rows u).valid.2.2 i).2) _ ((M.rows u).bottom (p u)).property) p (fun _ ↦ rfl)
  intro h
  have hi : Measurable (fun u ↦ (p u).val.1) := Measurable.fst h
  exact (along (M.ends M.row.bottom) hi).add (Measurable.snd h)

theorem vertical_field : RoofMap.Field (fun u ↦ (M.rows u).upMap) M.wcode := by
  constructor
  · intro p h
    apply (M.code_top _).mp
    simp only [Sheet.enter]
    exact (M.code_bottom p).mpr h
  · intro p h
    apply (M.code_bottom _).mp
    have he (u) : (M.rows u).bottom ((M.rows u).upMap.base.symm (p u)) =
        (M.rows u).top (p u) :=
      (M.rows u).bottom.apply_symm_apply _
    simp only [he]
    exact (M.code_top p).mpr h
  exact fun _ h ↦ along (f:=M.r) M.heights (Measurable.fst h)

variable (p : ∀ u, (M.rows u).Points)

theorem code_read : (Measurable fun u ↦ (M.rows u).read (p u)) ↔
    Coded (liftCode M.wcode) (fun u ↦ (p u).val) := by
  constructor
  · intro h
    have hx := (M.code_top (fun u ↦ (p u).val.1)).mp h.fst
    exact Measurable.prodMk hx h.snd
  intro h
  exact ((M.code_top (fun u ↦ (p u).val.1)).mpr (Measurable.fst h)).prodMk (Measurable.snd h)

theorem read_up (hp : Measurable fun u ↦ (M.rows u).read (p u))
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun u ↦ (M.rows u).read ((M.rows u).V.move (t u) (p u)) := by
  apply (M.code_read _).mpr
  simp only [Sheet.V,realize_time,Equiv.refl_symm,Equiv.refl_apply]
  exact M.vertical_field.motion p ((M.code_read p).mp hp) ht


end Canopy

end Fabric

end PMix.Fixed
