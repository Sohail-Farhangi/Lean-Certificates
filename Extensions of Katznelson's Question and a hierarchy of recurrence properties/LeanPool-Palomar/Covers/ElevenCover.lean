module
public import Covers.Classified
public import Covers.UniqueProfile

/-! The simultaneous boundary theorem with the consecutive eleven-cover. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}
open Refreshing
set_option synthInstance.maxSize 1024

theorem antichain_result (hn : S.Nonempty) (hs : IsClosed S) (ha : Antichain S) : Result S := by
  obtain ⟨C⟩ := Charts.scale
  obtain ⟨P⟩ := Routing.plan hn
  obtain ⟨acc⟩ := Stages.allowance (choices P) (div_pos C.tol (by norm_num : (0:ℝ) < 4))
  obtain ⟨r,⟨h⟩⟩ := Stages.schedule acc
  obtain ⟨F,hf⟩ := install (choices P)
  let D' : Device S := ⟨P,r,supplyAt r,F⟩
  obtain ⟨A⟩ := beat (D:=D') C ⟨acc,h⟩
  exact (classify (B:=A) hs hf).result hs ha (supplied r)

theorem complete (P : Set Profile) (hn : P.Nonempty) (hs : IsClosed P) : Result P := by
  obtain ⟨_,hw,hc,ha,⟨e⟩⟩ := recode P hn hs
  exact (antichain_result hw hc ha).back e

end Katznelson.Eleven.Tempo
end
