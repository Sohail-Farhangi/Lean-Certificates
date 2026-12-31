module

public import PCoeff.Canopy

/-! # Measurability of both directions of the horizontal return -/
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


abbrev rcode (u : Ω) : Strip (M.r u) → Fin n × ℝ := Subtype.val

theorem extents (i : Fin n) : Measurable fun u ↦ (M.rows u).extent i := by
  change Measurable fun u ↦ stackHeight M.m.a M.m.b (M.r u) i
  unfold stackHeight
  split
  · exact measurable_const
  split
  · exact (M.heights _).add (M.heights _)
  exact M.heights _

def F := (choose_rows M.m).choose
def L := (Equiv.swap M.m.a M.m.b).trans (choose_rows M.m).choose_spec.choose

variable {q : Ω → Fin n × ℝ}

theorem stack (h : Measurable q) :
    Measurable fun u ↦ stackRaw M.m.a M.m.b (M.r u) (q u) := by
  unfold stackRaw
  exact Measurable.ite (measurableSet_eq_fun h.fst measurable_const)
    (measurable_const.prodMk ((M.heights _).add h.snd)) h

theorem unstack (h : Measurable q) :
    Measurable fun u ↦ unstackRaw M.m.a M.m.b (M.r u) (q u) := by
  unfold unstackRaw
  exact Measurable.ite ((measurableSet_eq_fun h.fst measurable_const).inter
    (measurableSet_le (M.heights _) h.snd))
    (measurable_const.prodMk (h.snd.sub (M.heights _))) h

theorem weave (h : Measurable q) :
    Measurable fun u ↦ weaveRaw M.F M.L (M.rows u).high (M.r u) (M.rows u).extent (q u) := by
  have mf := (measurable_of_countable M.F).comp h.fst
  have ml := (measurable_of_countable M.L).comp h.fst
  unfold weaveRaw
  exact Measurable.ite (measurableSet_lt h.snd (along M.highs mf)) (mf.prodMk h.snd)
    (ml.prodMk ((h.snd.sub (along M.extents h.fst)).add (along M.heights ml)))

theorem unweave (h : Measurable q) :
    Measurable fun u ↦ unweaveRaw M.F M.L (M.rows u).high (M.r u) (M.rows u).extent (q u) := by
  have mf := (measurable_of_countable M.F.symm).comp h.fst
  have ml := (measurable_of_countable M.L.symm).comp h.fst
  unfold unweaveRaw
  exact Measurable.ite (measurableSet_lt h.snd (along M.highs h.fst)) (mf.prodMk h.snd)
    (ml.prodMk ((h.snd.sub (along M.heights h.fst)).add (along M.extents ml)))

variable (p : ∀ u, Strip (M.r u))

theorem glued (h : Coded M.rcode p) :
    Coded M.rcode (fun u ↦ (M.rows u).glue (p u)) :=
  M.weave (M.stack (q:=fun u ↦ (p u).val) h)

theorem unglued (h : Coded M.rcode p) :
    Coded M.rcode (fun u ↦ (M.rows u).glue.symm (p u)) :=
  M.unstack (M.unweave (q:=fun u ↦ (p u).val) h)

end Canopy

end Fabric

end PMix.Fixed
