module
public import Covers.Watch
public import Covers.Fifth

/-! A single strictly ergodic weakly mixing and uniformly rigid zero-entropy witness, with four translates. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Clock
open Finset Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler ShortCover

open Dynamics Paper Revised Sections
variable {X : Set Ω} (C : Record X) (p : C(Spin,Spin)) (M : Margin)

theorem avoids (h : X ⊆ field p M.δ) :
    Avoid (C.T.homeo 1) (observe p) M.δ (times C p M) := by
  intro t ht x
  rw [read]
  apply lt_of_le_of_lt (dist_triangle _ (p (x.val 5)) _)
  have hx : dist (p (x.val 5)) (R^5 * observe p x) < M.δ/2 := by
    simpa only [show (5:Fin 6).val = 5 by rfl,Nat.cast_ofNat,Set.mem_ofPred_eq,observe]
      using Set.mem_iInter.mp (h x.property).2 (5:Fin 6)
  exact (add_lt_add (ht.2 x.val x.property) hx).trans_eq (add_halves _)

def CoveredObstruction (S : Set ℕ) := ∃ (X : Set Ω) (_ : IsClosed X) (_ : X.Nonempty)
    (F : X ≃ₜ X) (μ : ProbabilityMeasure X) (U : Set X),
    Strict F ∧ Rigid F ∧ WeakMix F (μ : Measure X) ∧
    Ergodic (Prod.map F F) ((μ : Measure X).prod (μ : Measure X)) ∧
    coverEntropy F Set.univ = 0 ∧ FourOpen F S U

theorem obstruction (h : X ⊆ field p M.δ) : CoveredObstruction (times C p M) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  have : Nonempty X := C.nonempty.to_subtype
  obtain ⟨μ,hμ⟩ := C.T.ergodic_exists
  have hc : Continuous (observe (X:=X) p) :=
    p.continuous.comp ((continuous_apply (0:ℤ)).comp continuous_subtype_val)
  have hU := lemma14_1 M hc (short C p M h) (avoids C p M h)
  exact ⟨X,C.closed,C.nonempty,C.T.homeo 1,μ,_,strict_of_system _ C.minimal C.unique,
    C.rigidity,C.weak hμ.1,square C hμ,zero_of_rigid (C.T.cont 1) C.rigidity,hU⟩



end Katznelson.ZeroCase.Clock
end
