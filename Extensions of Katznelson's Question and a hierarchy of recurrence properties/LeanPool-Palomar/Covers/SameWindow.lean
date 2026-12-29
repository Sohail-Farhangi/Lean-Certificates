module
public import Covers.ObservedDelta
public import Covers.Distal
public import Revision.XDWStatement

/-! All five estimates of Section 19 for the same observed words and final return set, including the strict fifth-power threshold. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Set Filter Topology Function MeasureTheory TopologicalSpace Spin
open Sampler ShortCover Window NilBohr NilBohr.Alweiss NilBohr.Arithmetic
open Lifting.Averaging

variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)

open Lifting Revised Paper Dynamics Sections Drive Lifting.Averaging.Positive

def Estimates (E : ℕ → Set ℕ) :=
    (∀ x ∈ X, ∀ i : Fin 6, dist (p (x (i.val:ℤ))) (ShortCover.R^i.val * p (x 0)) < M.δ/2) ∧
    (∀ j, (E j).Finite ∧ (E j).Nonempty ∧ ∀ d ∈ E j, 0 < d) ∧
    Tendsto (fun j => sInf (E j)) atTop atTop ∧
    Tendsto (fun j => sSup ((fun d : ℕ => delta C p (d-1:ℤ)) '' E j)) atTop (𝓝 0) ∧
    (∀ j : ℕ, ∀ β : Fin j → UnitAddCircle, ∃ d ∈ E j, ‖d • β‖ < (1/2:ℝ)^j) ∧
    (∀ W ∈ arithmeticFilter, ∀ᶠ j in atTop, (E j ∩ W).Nonempty) ∧
    times C p M = {t : ℕ | 0 < t ∧ delta C p (t-5:ℤ) < M.δ/2}

theorem equations (h : X ⊆ field p M.δ) : Estimates C p M (D C) :=
  ⟨fun _ hx i => Set.mem_iInter.mp (h hx).2 i, (Window.equations C).2.1,
    Window.first C,window_limit C p,Window.rotation C,fun _ hw => Window.nil C hw,revised_set C p M⟩

theorem same_window :
    ∃ (X : Set Ω) (C : Record X) (p : C(Spin,Spin)) (M : Margin) (E : ℕ → Set ℕ)
      (μ : ProbabilityMeasure X) (U : Set X),
      Estimates C p M E ∧
      (∀ Y, ByComponents SkewTower Y → AdmissibleReturns (times C p M) Y) ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        (T : System Z), T.Minimal → Distal T → OpenReturns (times C p M) T) ∧
      LinearPointwise (times C p M) ∧ JointPointwise (times C p M) ∧
      (∀ F, Works (times C p M) F ↔ JointRoot F) ∧
      Strict (C.T.homeo 1) ∧ Rigid (C.T 1) ∧ C.T.ErgodicLaw μ ∧
      WeakMix (C.T 1) (μ : Measure X) ∧
      Ergodic (Prod.map (C.T 1) (C.T 1)) ((μ : Measure X).prod (μ : Measure X)) ∧
      coverEntropy (C.T 1) Set.univ = 0 ∧ FourOpen (C.T.homeo 1) (times C p M) U := by
  obtain ⟨M⟩ := margin
  obtain ⟨p,A,hA⟩ := model M.dpos
  obtain ⟨X,⟨C⟩,h⟩ := build A (by rw [hA]; exact fun x hx => hx.1)
  rw [hA] at h
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  have : Nonempty X := C.nonempty.to_subtype
  obtain ⟨μ,hμ⟩ := C.T.ergodic_exists
  have hc : Continuous (observe (X:=X) p) :=
    p.continuous.comp ((continuous_apply (0:ℤ)).comp continuous_subtype_val)
  have hU := lemma14_1 M hc (short C p M h) (avoids C p M h)
  have hp := admissible C p M
  exact ⟨X,C,p,M,D C,μ,_,equations C p M h,hp,fun _ => distal_open hp,
    pointwise C p M,joint C p M,fun F =>
      ⟨necessary,fun hf => near_five C p M (near_of_hit (jointly_intersective hf))⟩,
    strict_of_system _ C.minimal C.unique,C.rigidity,hμ,C.weak hμ.1,
    square C hμ,zero_of_rigid (C.T.cont 1) C.rigidity,hU⟩

end Katznelson.ZeroCase.Clock
end
