module

public import PMix.ReelDecomposition

/-! # Closed envelopes for a sequence of varying maps -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : ℕ → X → Y} {g : X → Y}

def Approaches (f : ℕ → X → Y) (g : X → Y) (x : X) :=
  Tendsto (Function.uncurry f) (atTop ×ˢ 𝓝 x) (𝓝 (g x))

def cap (f : ℕ → X → Y) (S : Set Y) (n : ℕ) : Set X :=
  closure {x | ∃ j ≥ n, f j x ∈ S}

omit [TopologicalSpace Y] in
theorem decreasing (S : Set Y) : Antitone (cap f S) := by
  intro n m h
  exact closure_mono fun x ⟨j,hj,he⟩ ↦ ⟨j,h.trans hj,he⟩

theorem caps {S : Set Y} (hs : IsClosed S) {x : X} (h : Approaches f g x)
    (hx : x ∈ ⋂ n, cap f S n) : g x ∈ S := by
  by_contra hn
  obtain ⟨P,hP,Q,hQ,h₁⟩ := eventually_prod_iff.mp
    (h.eventually (hs.isOpen_compl.eventually_mem hn))
  obtain ⟨n,hn'⟩ := eventually_atTop.mp hP
  have h₂ := (mem_iInter.mp hx n)
  obtain ⟨z,hz,j,hj,he⟩ := mem_closure_iff_nhds.mp h₂ {z | Q z} hQ
  exact h₁ (hn' j hj) hz he

theorem by_seq [FirstCountableTopology X] {x : X}
    (h : ∀ a : ℕ → ℕ, Tendsto a atTop atTop → ∀ z : ℕ → X, Tendsto z atTop (𝓝 x) →
      Tendsto (fun j ↦ f (a j) (z j)) atTop (𝓝 (g x))) : Approaches f g x := by
  apply tendsto_iff_seq_tendsto.mpr
  exact fun u hu ↦ h _ hu.fst _ hu.snd

end PMix.Weak
