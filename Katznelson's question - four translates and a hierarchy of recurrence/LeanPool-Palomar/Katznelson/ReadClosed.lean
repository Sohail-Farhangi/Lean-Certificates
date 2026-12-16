module
public import Katznelson.ReadEstimate

/-! The full-profile error bounds form a closed condition. This avoids choosing different exceptional sets for different weak limits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

def initial (n : ℕ) (p : Profile) := fun j : Fin n => p j.val

theorem initial_cont (n : ℕ) : Continuous (initial n) :=
  continuous_pi fun i => continuous_apply i.val

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X]

def track (b : X → Profile) (v : ℝ≥0∞) : Set (Profile × ProbabilityMeasure X) :=
  {p | (p.2 : Measure X) {x | b x ≠ p.1} ≤ v}

omit [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X] in
theorem track_eq (b : X → Profile) (v : ℝ≥0∞) :
    track b v = ⋂ n : ℕ, ⋂ u : Fin n → Bool,
      {p | initial n p.1 ≠ u} ∪
      {p | (p.2 : Measure X) {x | initial n (b x) ≠ u} ≤ v} := by
  ext y
  constructor
  · intro h
    refine mem_iInter₂.mpr fun n u => ?_
    by_cases he : initial n y.1 = u
    · right
      subst u
      refine (measure_mono ?_).trans h
      intro x hx hf
      exact hx (congrArg _ hf)
    exact Or.inl he
  intro h
  let U (n : ℕ) := {x | initial n (b x) ≠ initial n y.1}
  have mono : Monotone U := by
    intro i j hij x hx he
    apply hx
    funext k
    exact congrFun he (Fin.castLE hij k)
  have eq : {x | b x ≠ y.1} = ⋃ n, U n := by
    ext x
    refine ⟨fun hn => ?_,fun h' he => ?_⟩
    · by_contra hx
      apply hn
      funext k
      have hq : initial (k+1) (b x) = initial (k+1) y.1 :=
        Classical.byContradiction fun e => hx (mem_iUnion.mpr ⟨k+1,e⟩)
      exact congrFun hq ⟨k,by omega⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp h'
    exact hn (congrArg _ he)
  change (y.2 : Measure X) {x | b x ≠ y.1} ≤ v
  rw [eq,mono.measure_iUnion]
  exact iSup_le fun n => (mem_iInter₂.mp h n (initial n y.1)).resolve_left (fun ne => ne rfl)

theorem track_closed {b : X → Profile} (hb : Continuous b) (v : ℝ≥0∞) :
    IsClosed (track b v) := by
  rw [track_eq]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro u
  have hc : IsClosed {p : Profile × ProbabilityMeasure X | initial n p.1 ≠ u} :=
    (isClosed_discrete {u}ᶜ).preimage ((initial_cont n).comp continuous_fst)
  have ho : IsOpen {x | initial n (b x) ≠ u} :=
    (isClosed_singleton (x:=u)).isOpen_compl.preimage ((initial_cont n).comp hb)
  exact hc.union (((law_lsc ho).isClosed_preimage v).preimage continuous_snd)

end Katznelson.Reading
end
