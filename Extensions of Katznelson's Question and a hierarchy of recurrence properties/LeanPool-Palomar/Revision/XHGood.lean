module
public import Revision.XHFilter
public import Revision.UProcess

/-! Definition 16.1 directly with positive natural times, open neighborhoods, linear phases and the upper tie rule. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open Lifting
variable {G : Type} [Group G] [TopologicalSpace G] (T : G) (Z : Process) (d : G)

def PrintedGood :=
  ∀ U ∈ 𝓝 d, ∀ H : Set Phase, H.Finite → (∀ f ∈ H, Linear f) → ∀ η : ℝ, 0 < η →
    ∀ M : ℕ, 0 < M → ∀ A, Z.Pos A → ∀ F : Set Time, F.Finite → (∀ f ∈ F, Expr f) →
      ∃ n : ℕ, M ≤ n ∧ (∀ f ∈ H, ‖(f n : UnitAddCircle)‖ < η) ∧
        T^n ∈ U ∧ Z.Pos (Z.Part A F n)

theorem printed_iff : PrintedGood T Z d ↔ Good T Z d := by
  constructor
  · intro h U hu W hw L A ha F hf hc
    obtain ⟨H,hH,hh,η,he,hs⟩ := (phase_iff W).mp hw
    obtain ⟨n,hn,hn',ht,hp⟩ := h U hu H hH hh η he (L.toNat+1) (by omega) A ha F hf
      (fun f h => (integer_iff _).mp (hc f h))
    exact ⟨n,by omega,hs n hn',by rwa [zpow_natCast],hp⟩
  intro h U hu H hH hh η he M _ A ha F hf hc
  let W := {n : ℤ | ∀ f ∈ H, ‖(f n : UnitAddCircle)‖ < η}
  have hw := (phase_iff W).mpr ⟨H,hH,hh,η,he,fun _ h => h⟩
  obtain ⟨t,ht,hw',ht',hp⟩ := h U hu W hw M A ha F hf (fun f h => (hc f h).lower)
  refine ⟨t.toNat,by omega,?_⟩
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega)]
  exact ⟨hw',ht',hp⟩


end Katznelson.Expressions.Printed
end
