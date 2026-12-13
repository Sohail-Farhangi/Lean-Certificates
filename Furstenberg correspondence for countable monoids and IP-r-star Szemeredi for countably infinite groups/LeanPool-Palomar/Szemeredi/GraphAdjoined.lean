module
public import Szemeredi.GraphAdjoin

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Passing from a sampled physical row to a suffix diagram -/

namespace Suffix.Adjoin
variable {k d a : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : ProbabilityMeasure (ShiftSpace k)}
    (P : Adjoin Ω μ d a)

def rows (i : Fin (d+1)) : Ω × ShiftSpace k → ShiftSpace k :=
  Fin.cases Prod.snd (fun r z => P.row r z.1) i

@[simp] theorem rows_first (z : Ω × ShiftSpace k) :
    P.rows 0 z = z.2 := rfl

@[simp] theorem rows_old (r : Fin d) (z : Ω × ShiftSpace k) :
    P.rows r.succ z = P.row r z.1 := by simp [rows]

theorem readable (i : Fin (d+1)) :
    Measurable[Root.attach P.M (topFace d) inferInstance (opposite i)] (P.rows i) := by
  induction i using Fin.cases with
  | zero =>
    change Measurable[Root.attach P.M (topFace d) inferInstance (topFace d)]
      (Prod.snd : Ω × ShiftSpace k → ShiftSpace k)
    rw [Root.at_root]
    exact Measurable.of_comap_le le_sup_right
  | succ r =>
    rw [show Root.attach P.M (topFace d) (inferInstance : MeasurableSpace (ShiftSpace k))
        (opposite r.succ) = (P.M (opposite r.succ)).comap Prod.fst by simp [Root.attach,old_ne_top]]
    rw [show P.rows r.succ = P.row r ∘ Prod.fst from funext (P.rows_old r)]
    exact (P.read r).comp (Measurable.of_comap_le le_rfl)

def fields : Fields (Ω × ShiftSpace k) μ (d+1) a where
  ρ := P.ρ
  ω := P.ω
  M := Root.attach P.M (topFace d) inferInstance
  le := Root.attach_le P.le
  cg := Root.attach_cg P.cg
  mono := Root.mono maximal_top P.mono
  relative := Root.attach_relative maximal_top P.le P.mono P.rel P.local_draw P.sampling
  agree := P.agreement
  T g := Prod.map (P.T g) (outside k a g)
  ht z := Prod.ext (P.ht z.1) (by simp [outside,shift_one])
  ht' g h z := Prod.ext (P.hm g h z.1) (by simp [outside,shift_mul])
  stable := P.restrict_map
  ref := P.ref
  wit := P.wit
  row := P.rows
  readable := P.readable
  x := Prod.snd
  mp := P.mp
  diag := P.diag.mono fun z h i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ r => rw [rows_old,h]
  equiv g i := by
    induction i using Fin.cases with
    | zero => exact Eventually.of_forall fun z => rfl
    | succ r =>
      filter_upwards [P.proj.quasiMeasurePreserving.ae (P.equiv g r)] with z hz
      rw [rows_old,rows_old]
      exact hz

end Suffix.Adjoin
end Szemeredi.Graph
