module
public import Katznelson.FreeGenerator
public import Katznelson.OrbitTail

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Finset

open Function Set
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {N d : ℕ} {T : X ≃ₜ X}

/-- The rank of a circle tower controls tail returns at any of its points. -/
theorem CircleTower.vertical (hT : CircleTower d _ T) (x : X)
    {a : Torus N} (ha : Free a) :
    ∃ L : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ d ∧
      ∀ u ∈ L, ∀ U : Set (X × Torus N), IsOpen U →
        (x,fun i => (u i : UnitAddCircle)) ∈ U →
        ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ (T^[n] x,n • a) ∈ U := by
  obtain ⟨t,rfl,hind⟩ := lifts ha
  let b := torusPoint N t
  obtain ⟨Z, τ', hc', ht', R, g, hg, z, hz⟩ := hT.minimal_model x
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ := joint_fiber R hg.minimal b z
  obtain ⟨W,hw,he⟩ := hT.spectrum hg z hind
  have hr : Module.finrank ℝ W ≤ d := by simpa [emptyPrefix] using hw
  have hs (w : Fin N → ℤ) (hb : ∀ b ∈ H, ∑ j, w j • b j = 0) :
      (fun j => (w j : ℝ)) ∈ W := by
    obtain ⟨f,hf⟩ := row_eigen H hπ hfactor w hb
    exact he w f hf
  obtain ⟨L,hL,hsub⟩ := subspace_from_span H hH W hr hs
  refine ⟨L,hL,?_⟩
  intro u hu U hU hx k
  let F := joint R b
  let P := Prod.map g (id : Torus N → Torus N)
  have hf (v) (hv : v ∈ H) : (z,v) ∈ closure (Set.range fun n : ℕ => F^[n+1] (z,0)) := by
    simpa only [F,joint_iterate,zero_add] using hfiber _ hv
  have hh : P (z,fun i => (u i : UnitAddCircle)) ∈ U := by
    simpa only [P,Prod.map_apply,hz,id_eq] using hx
  obtain ⟨n,hn,h⟩ := orbit_tail F.continuous (hf 0 H.zero_mem)
    (hf _ (hsub u hu)) _ (hU.preimage (hg.cont.prodMap continuous_id)) hh k
  refine ⟨n,hn,?_⟩
  change P (F^[n] (z,0)) ∈ U at h
  simp only [P,F,joint_iterate,Prod.map_apply,zero_add,id_eq] at h
  rw [hg.intertwines.iterate_right,hz] at h
  exact h

end NilBohr.Alweiss
end
