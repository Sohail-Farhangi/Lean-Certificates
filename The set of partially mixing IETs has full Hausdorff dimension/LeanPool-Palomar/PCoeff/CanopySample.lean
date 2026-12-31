module

public import PCoeff.CanopyGlue
public import PCoeff.CanopyVertical

/-! # Measurable interpretation of observations on changing sheets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.RoofMap PMix.Reversal.Figure
open scoped Matrix
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable (M : Canopy Ω n)

theorem horizontal_field : RoofMap.Field (fun u ↦ (M.rows u).acrossMap) M.rcode :=
  ⟨M.glued,M.unglued,fun _ h ↦ along (f:=M.w) M.widths (Measurable.fst h)⟩

variable (p : ∀ u, (M.rows u).Points)

theorem code_swap : (Measurable fun u ↦ (M.rows u).read (p u)) ↔
    Coded (liftCode M.rcode) (fun u ↦ ((M.rows u).swap.symm (p u)).val) := by
  rw [M.code_read]
  have ht : Measurable (fun z : (Fin n × ℝ) × ℝ ↦ ((z.1.1,z.2),z.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  constructor
  · intro h
    have hm := ht.comp (show Measurable (fun u ↦ liftCode M.wcode u (p u).val) from h)
    exact hm
  intro h
  have hm := ht.comp (show Measurable
    (fun u ↦ liftCode M.rcode u ((M.rows u).swap.symm (p u)).val) from h)
  exact hm

theorem read_across (hp : Measurable fun u ↦ (M.rows u).read (p u))
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun u ↦ (M.rows u).read ((M.rows u).H.move (t u) (p u)) := by
  apply (M.code_swap _).mpr
  simp only [Sheet.H,realize_time,Equiv.symm_apply_apply]
  exact M.horizontal_field.motion (fun u ↦ (M.rows u).swap.symm (p u)) ((M.code_swap p).mp hp) ht

open Sheet
variable {x y : Ω → ℝ}

theorem wrap_base (hx : Measurable x) :
    Measurable fun u ↦ (basePoint (B := (M.rows u)) (x u)).val := by
  have hw : Measurable fun u ↦ (M.rows u).W := by
    change Measurable fun u ↦ ∑ i, M.w u i
    exact Finset.measurable_fun_sum _ (fun i _ ↦ M.widths i)
  have he (u) : (basePoint (B := (M.rows u)) (x u)).val =
      if x u ∈ Ico 0 (M.rows u).W then x u else 0 := by
    simp only [basePoint]
    split <;> rfl
  simp only [he]
  exact Measurable.ite ((measurableSet_le measurable_const hx).inter
    (measurableSet_lt hx hw)) hx measurable_const

theorem wrap (hx : Measurable x) (hy : Measurable y) :
    Measurable fun u ↦ (M.rows u).read ((M.rows u).put (x u) (y u)) := by
  let p u := (M.rows u).top.symm (basePoint (B := (M.rows u)) (x u))
  have hp : Coded M.wcode p := by
    apply (M.code_top p).mp
    simp only [p,Equiv.apply_symm_apply]
    exact M.wrap_base hx
  have he (u) : (M.rows u).put (x u) (y u) =
      (M.rows u).upMap.project (p u,y u) := by
    rw [put,Drawing.put,realize_coord]
    rfl
  simp only [he]
  exact (M.code_read _).mpr (M.vertical_field.projection (fun u ↦ (p u,y u))
    (Measurable.prodMk hp hy))

open PMix.Variation

theorem watch {p : Ω → Graph} (hp : Measurable p) :
    Measurable fun u ↦ (M.rows u).snapshot ((M.rows u).snapBack (p u)) :=
  (M.wrap hp.fst.fst hp.fst.snd).prodMk (M.wrap hp.snd.fst hp.snd.snd)

theorem watch_across {p : Ω → Graph} (hp : Measurable p) (t : ℝ) :
    Measurable fun u ↦ (M.rows u).snapshot
      ((M.rows u).H.together.move t ((M.rows u).snapBack (p u))) :=
  (M.read_across (fun u ↦ ((M.rows u).snapBack (p u)).1) (M.watch hp).fst
    measurable_const).prodMk
  (M.read_across (fun u ↦ ((M.rows u).snapBack (p u)).2) (M.watch hp).snd
    measurable_const)

theorem watch_up {p : Ω → Graph} (hp : Measurable p) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun u ↦ (M.rows u).snapshot
      ((M.rows u).V.together.move (t u) ((M.rows u).snapBack (p u))) :=
  (M.read_up (fun u ↦ ((M.rows u).snapBack (p u)).1) (M.watch hp).fst ht).prodMk
  (M.read_up (fun u ↦ ((M.rows u).snapBack (p u)).2) (M.watch hp).snd ht)


end Canopy

end Fabric

end PMix.Fixed
