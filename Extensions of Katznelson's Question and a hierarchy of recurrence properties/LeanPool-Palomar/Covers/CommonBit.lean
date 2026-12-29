module
public import Covers.Threshold

/-! Proposition 27.2. The same index works before and after one step. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

def lit (x : D.X) (i : Index) := B.threshold x < val B.C i (D.eye x)

theorem dark {a d : Jump D.P D.A} (h : a.Next d) (x : D.X) (i : Index) (hx : B.lit x i) :
    ¬ B.lit (B.flow (B.labels.num a - B.labels.num d) x) i := fun hy =>
  repel B.C (B.separate h x) i ((B.bounds x).1.trans hx.le)
    ((B.bounds _).1.trans hy.le)

theorem proposition27_2 (x : D.X) :
    (∃ i, B.lit x i ∧ B.lit (B.flow 1 x) i) ∧
    ∀ r ∈ B.R, ∀ i, B.lit x i → ¬ B.lit (B.flow r x) i := by
  constructor
  · obtain ⟨i,hi,hj⟩ := overlap B.C (B.brake ⟨1,by decide⟩ x)
    refine ⟨i,(B.bounds x).2.trans_lt hi,(B.bounds _).2.trans_lt ?_⟩
    rw [show (1:ℤ) = ((1:ℕ):ℤ) by rfl,B.beat_at]
    exact hj
  rintro _ ⟨a,d,h,rfl⟩ i hx hy
  let n := B.labels.num a - B.labels.num d
  change B.lit (B.flow (n.natAbs:ℤ) x) i at hy
  have he : (n.natAbs:ℤ) = n ∨ (n.natAbs:ℤ) = -n := by omega
  rcases he with e|e
  · rw [e] at hy
    exact B.dark h x i hx hy
  rw [e] at hy
  have hz := B.dark h _ i hy
  change ¬ B.lit (B.flow n (B.flow (-n) x)) i at hz
  rw [← System.add,add_neg_cancel,System.zero] at hz
  exact hz hx

end Katznelson.Eleven.Tempo
end
