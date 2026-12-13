module
public import Szemeredi.Cap
public import Szemeredi.NullIP
public import Szemeredi.TreeSharp
public import Szemeredi.WAPComplexMean
public import Szemeredi.QuotientObstruction

/-! # The four examples and the obstruction to a positive quotient source -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Szemeredi.FreeExamples
open QuotientObstruction
abbrev F := FreeGroup (Fin 2)

local instance : Countable F := inferInstanceAs (Countable (Quot _))
local instance : TopologicalSpace F := ⊥
local instance : DiscreteTopology F := ⟨rfl⟩

/-- In the annular example an invariant mean exists unconditionally. For
every such mean the lower content vanishes and the upper content is one. -/
theorem annuli :
    let B := Annuli.retained (Fin 2)
    dmp B = 1 ∧ dmp Bᶜ = 1 ∧
    (∃ m : Amenable.ComplexWAP.State F, m.Invariant) ∧
    ∀ m : Amenable.ComplexWAP.State F, m.Invariant →
      m.lower B = 0 ∧ m.upper B = 1 ∧ m.upper Bᶜ = 1 := by
  obtain ⟨hB,hD⟩ := Annuli.full_density (α := Fin 2)
  obtain ⟨m,hm,_⟩ := Amenable.ComplexWAP.State.ryll_nardzewski F
  refine ⟨hB,hD,⟨m,hm⟩,fun n hn => ?_⟩
  have hb := Amenable.ComplexWAP.State.bounds hn (Annuli.retained (Fin 2))
  have hd := Amenable.ComplexWAP.State.bounds hn (Annuli.retained (Fin 2))ᶜ
  rw [Amenable.ComplexWAP.State.lower_eq]
  exact ⟨Amenable.WAPMean.lower_zero_right hn.real Annuli.removed_thick,
    le_antisymm hb.2.2.2.1 (hB.ge.trans hb.2.2.1),
    le_antisymm hd.2.2.2.1 (hD.ge.trans hd.2.2.1)⟩

theorem all_four {c : ℝ} (hc : -1 < c) :
    ∃ u : F → ℝ, (∀ x, u x ∈ Set.Icc 0 1) ∧ dmp (Tree.minima u) = 1/2 ∧
      Tendsto (fun n => Tree.frequency (Tree.minima u) (Tree.ball n)) atTop (𝓝 (1/5)) ∧
      Tendsto (fun n => Tree.frequency (Tree.minima u) (Tree.sphere n)) atTop (𝓝 (1/5)) ∧
      ∀ B ∈ ({NullIP.B,Cap.B c,Tree.minima u,Annuli.retained (Fin 2)} : Set (Set F)),
        NoCoset B := by
  obtain ⟨u,hu,hd,hb,hs,hn,_⟩ := Tree.tree_example
  refine ⟨u,hu,hd,hb,hs,?_⟩
  rintro _ (rfl|rfl|rfl|h)
  · exact fun w N _ => NullIP.no_coset w N
  · exact fun w N _ => Cap.no_coset hc w N
  · exact fun w N _ => hn w N
  · rw [Set.mem_singleton_iff] at h
    rw [h]
    exact fun w N _ => Annuli.no_coset w N

end Szemeredi.FreeExamples
