module
public import Szemeredi.ArrayRealGrid

/-!
# Reading the same function at all copies of each type

A countable set of template strings is recorded at the origin.
Localization transports each string to every copy, using identical
bit positions. The formulas are valid at every physical time.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face Hierarchy)
open Szemeredi.Seeds (Obs readBit)
open Szemeredi.Seeds.RealBits (Strings)
open Szemeredi.Seeds.Grid (Node Noise Full cell support roll roll_meas)
open Szemeredi.Graph.Hierarchy (Keys)

variable {d : ℕ} {S X J : Type} [MeasurableSpace X]
    {ρ : ProbabilityMeasure (Cell (Face d) X)}

structure Templates (S : Type) (d : ℕ) (X J : Type) [MeasurableSpace X] where
  code : S → Face d → X → J → ℕ → Bool
  measurable : ∀ s i j, Measurable (fun x => code s i x j)

namespace Templates

variable (R : Templates S d X J) (K : Keys ρ) (F : Family d S)

def originCodes : Strings S (Noise d) (Face d × J) where
  value := fun s x a => R.code s a.1 (roll K x (cell 0 a.1)) a.2
  meas := fun a s => (R.measurable s a.1 a.2).comp
    ((measurable_pi_apply (cell 0 a.1)).comp (roll_meas K))

def tests := range (R.originCodes K).bit

theorem countable [Countable J] : (R.tests K).Countable := countable_range _

theorem select (h : R.tests K ⊆ F.lists.tests) :
    ∃ e : Face d → J → ℕ → ℕ, ∀ (s : S) (x : Noise d) (u : Node d) (j : J) (n : ℕ),
      F.bits (F.lists.encode s x) u (e (support u) j n) =
        R.code s (support u) (roll K x u) j n := by
  let P := R.originCodes K
  have hp : P.present F.lists := h
  choose e he using fun i j n => F.full
    ⟨P.bit ((i,j),n),hp (mem_range_self _)⟩
  refine ⟨e, fun s x u j n => ?_⟩
  rw [F.bits_eval,he]
  let a := ((support u,j),n)
  have hb := congrFun (F.lists.coord_encode (hp (mem_range_self a)) s) (localNoise u x)
  rw [← hb]
  have hv := congrFun (congrFun (P.read_encode F.lists hp s (localNoise u x)) a.1) a.2
  apply hv.trans
  change R.code s (support u) (roll K (localNoise u x) (cell 0 (support u))) j n = _
  rw [roll_restrict]

end Templates
end Szemeredi.Moments.Listing
