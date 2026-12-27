module
public import Szemeredi.GraphPredBound
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Implementing predicted local names by actual maps -/

namespace Diagram
variable {X Y R J G : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Semigroup G] [Fintype J] [StandardBorelSpace Y] {D : Diagram J Y R X}
    {F : Finset (RowIndex R X)} {K : Finset (LawIndex J Y)}
    {B : Type} [MeasurableSpace B] [Finite B] [MeasurableSingletonClass B]
    {C : Recording D F K B} {V : Motions G R X} {p : Ultrafilter G}

theorem Recording.Simulation.realize (S : C.Simulation V p)
    {A : Set G} (ha : A ∈ p) {ε : ℝ} (he : 0 < ε) :
    ∃ s : D.Times G, s.1 ∈ A ∧
      (∀ i ∈ F, (D.present V).cost i.1 i.2.val s < ε) ∧
      ∀ k ∈ K, dist (((D.present V).law k.1 : Measure (Cell J Y)).real
        ((D.present V).maps.motion.act s ⁻¹' k.2.val)) ((D.ref : Measure (Cell J Y)).real k.2.val) < ε := by
  classical
  let : S.L.NeBot := S.ne
  let δ : ℝ := ε / 2 / (Fintype.card J + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (Fintype.card J : ℝ) * δ + δ = ε / 2 := by
    rw [← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  have hδ'' : δ ≤ ε/2 := by nlinarith [show (0 : ℝ) ≤ Fintype.card J by positivity]
  have hp : ∀ᶠ i in S.L, ∀ r, C.error V (S.time i) (S.predict i) r < ε/2 :=
    eventually_all.mpr fun r => (S.physics r).eventually (gt_mem_nhds (half_pos he))
  have hl : ∀ᶠ i in S.L, ∀ k : K, dist (C.testProb (S.predict i) k)
      ((D.ref : Measure (Cell J Y)).real k.val.2.val) < ε/2 := by
    apply eventually_all.mpr
    intro k
    have ht := S.law k.val.1 (C.decode k)
    rw [C.decoded] at ht
    exact Metric.tendsto_nhds.mp ht _ (half_pos he)
  have ht : ∀ᶠ i in S.L, S.time i ∈ A := S.tend.eventually (show ∀ᶠ g in (p : Filter G), g ∈ A from ha)
  obtain ⟨i,hi,hi',h₁,a,h₂⟩ := (ht.and (hp.and (hl.and (S.replace_all hδ)))).exists
  refine ⟨(S.time i,a),hi,?_,?_⟩
  · intro r hr
    refine (C.physical_bound V (S.predict i) a _ ⟨r,hr⟩).trans_lt ?_
    exact (add_lt_add_of_lt_of_le (hi' ⟨r,hr⟩) ((h₂ _).trans hδ'')).trans_eq (add_halves ε)
  · intro k hk
    have hf := C.law_bound V (S.meas i) a (S.time i) ⟨k,hk⟩
    have hs := hf.trans (Finset.sum_le_sum (fun j _ => h₂ j))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    refine (dist_triangle _ (C.testProb (S.predict i) ⟨k,hk⟩) _).trans_lt ?_
    have hh := add_lt_add_of_le_of_lt hs (h₁ ⟨k,hk⟩)
    exact hh.trans_le (by linarith)

def Simulable (D : Diagram J Y R X) (V : Motions G R X) (p : Ultrafilter G) : Prop :=
  ∀ (F : Finset (RowIndex R X)) (K : Finset (LawIndex J Y)),
    Nonempty ((D.recording F K).Simulation V p)

theorem Simulable.admissible (h : D.Simulable V p) :
    ((D.present V).admissible p).Nonempty := by
  classical
  apply Stationary.Tests.mem_of_finite
  intro A ha F K ε he
  let F' : Finset (RowIndex R X) := F
  let K' : Finset (LawIndex J Y) := K
  obtain ⟨S⟩ := h F' K'
  have hreal := Recording.Simulation.realize (B := ↥F' ⊕ ↥K' → Bool) S ha he
  exact hreal

end Diagram
end Szemeredi.Graph
