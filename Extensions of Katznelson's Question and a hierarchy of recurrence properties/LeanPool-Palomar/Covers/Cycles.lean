module
public import Covers.Engine
public import Covers.Preserving
public import Covers.Approx

/-! Adjoining an eleven-level clock does not sacrifice the full group of changes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Loom
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

variable (S : Loom)

def root11 (a : Deck) : Deck := fun i j => small 11 (a i j)

theorem power11 (a : Deck) : (11:ℕ) • root11 a = a :=
  funext fun i => funext fun j => n_small (by decide) _

theorem Engine.mult {S : Loom} (E : S.Engine) {f : Motion S.Space} (hf : f ∈ S.moves) :
    f ∈ closure (Set.range fun n : ℕ => E.T^(11*n)) := by
  obtain ⟨n,a,h,rfl⟩ := hf
  rw [← S.ray_eq h,← power11 a,ray_pow]
  have hh : Continuous (fun t : Motion S.Space => t^11) := continuous_id.pow _
  apply map_mem_closure hh (E.dense (S.ray_mem n (root11 a)))
  rintro _ ⟨i,rfl⟩
  exact ⟨i,by dsimp; rw [← pow_mul,mul_comm]⟩

theorem Engine.stable {S : Loom} (E : S.Engine) {μ : ProbabilityMeasure S.Space}
    (hμ : (Paper.action E.T.home).InvariantLaw μ) {g : Motion S.Space} (hg : g ∈ S.moves) :
    MeasurePreserving g.home (μ:Measure S.Space) μ := by
  apply preserves μ _ (E.dense hg)
  have h := hμ 1
  change MeasurePreserving (⇑(E.T.home ^ (1:ℤ))) _ _ at h
  rwa [zpow_one] at h

theorem Engine.pick {S : Loom} (E : S.Engine) {Y : Type} [PseudoMetricSpace Y]
    {f : S.Space → Y} (hf : Continuous f)
    {g : Motion S.Space} (hg : g ∈ S.moves) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, Close f ε (E.T^(11*n)) g := by
  obtain ⟨_,h,⟨n,rfl⟩⟩ := mem_closure_iff_nhds.mp (E.mult hg) _ (close_nhds hf he g)
  exact ⟨n,h⟩

end Katznelson.Eleven.Loom
end
