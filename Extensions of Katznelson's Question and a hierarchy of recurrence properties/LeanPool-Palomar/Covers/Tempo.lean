module
public import Covers.Sound
public import Covers.Readout
public import Covers.Fork

/-! A common slow generator and a single set of integer distances. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Gears.UnitAt Routing Loom Stages Spin

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

open Charts

theorem slow (D : Device S) (C : Scale) : ∃ E : D.L.Engine, ∀ i : Fin 11,
    ∀ x, dist (D.eye x) (D.eye ((E.T ^ i.val).home x)) < C.ε := by
  have hn : ∀ᶠ g in 𝓝 (1 : Motion D.X), ∀ i : Fin 11, Close D.eye C.ε (g^i.val) 1 := by
    apply eventually_all.mpr
    intro i
    have hh : Tendsto (fun g : Motion D.X => g^i.val) (𝓝 1) (𝓝 1) := by
      have hg : Continuous (fun g : Motion D.X => g^i.val) := continuous_id.pow _
      simpa using hg.tendsto 1
    exact hh.eventually (close_nhds D.eye_cont C.tol _)
  obtain ⟨E,hE⟩ := D.L.engine (U:={g | ∀ i : Fin 11, Close D.eye C.ε (g^i.val) 1}) hn
  exact ⟨E,fun i x => (dist_comm _ _).trans_lt (hE i x)⟩

structure Tempo (D : Device S) where
  C : Scale
  H : D.Sound (C.ε/4)
  E : D.L.Engine
  labels : Labels D.P D.A
  ok : (tape D.P D.A).Runs E D.eye (C.ε/32) labels
  brake : ∀ i : Fin 11, ∀ x, dist (D.eye x) (D.eye ((E.T ^ i.val).home x)) < C.ε

theorem beat {D : Device S} (C : Scale) (h : D.Sound (C.ε/4)) : Nonempty (Tempo D) := by
  obtain ⟨E,he⟩ := slow D C
  obtain ⟨l,hl⟩ := (tape D.P D.A).run E D.eye_cont (div_pos C.tol (by norm_num : (0:ℝ) < 32))
  exact ⟨⟨C,h,E,l,hl,he⟩⟩

end Katznelson.Eleven
end
