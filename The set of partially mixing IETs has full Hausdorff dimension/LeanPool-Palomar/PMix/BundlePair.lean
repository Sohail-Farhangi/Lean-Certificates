module

public import PMix.BundleAcross
public import PMix.BundleDecode

/-! # Decoding a common planar pair on varying surfaces -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Variation

def decode : Graph → C.Pair :=
  Prod.map (fun z : Plane ↦ C.put z.1 z.2) (fun z : Plane ↦ C.put z.1 z.2)

theorem mdecode : Measurable C.decode :=
  (Zip.Return.mput C).prodMap (Zip.Return.mput C)

theorem decode_snap (p : C.Pair) : C.decode (C.snapshot p) = p :=
  Prod.ext (C.put_inside _) (C.put_inside _)

end PMix.Sectors.Board.Rows
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

open PMix.Variation

theorem watch {p : Ω → Graph} (hp : Measurable p) :
    Measurable fun u ↦ (M.rows u).snapshot ((M.rows u).decode (p u)) :=
  (M.wrap hp.fst.fst hp.fst.snd).prodMk (M.wrap hp.snd.fst hp.snd.snd)

theorem watch_across {p : Ω → Graph} (hp : Measurable p) (t : ℝ) :
    Measurable fun u ↦ (M.rows u).snapshot
      ((M.rows u).H.together.move t ((M.rows u).decode (p u))) :=
  (M.read_across (fun u ↦ ((M.rows u).decode (p u)).1) (M.watch hp).fst
    measurable_const).prodMk
  (M.read_across (fun u ↦ ((M.rows u).decode (p u)).2) (M.watch hp).snd
    measurable_const)

theorem watch_up {p : Ω → Graph} (hp : Measurable p) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun u ↦ (M.rows u).snapshot
      ((M.rows u).V.together.move (t u) ((M.rows u).decode (p u))) :=
  (M.read_up (fun u ↦ ((M.rows u).decode (p u)).1) (M.watch hp).fst ht).prodMk
  (M.read_up (fun u ↦ ((M.rows u).decode (p u)).2) (M.watch hp).snd ht)

end Canopy
end PMix.Reversal.Figure
