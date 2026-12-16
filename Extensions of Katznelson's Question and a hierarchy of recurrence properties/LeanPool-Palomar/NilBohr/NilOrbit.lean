module

public import NilBohr.NilReturn
public import NilBohr.ArithmeticOrbits

/-!
# A dense orbit in a nilsystem implies minimality

Arithmetic approximation holds at every point before minimality is
assumed. Thus every point has syndetic returns, and the closure of each
positive orbit is a minimal subsystem.
-/

@[expose] public section
namespace NilBohr.NilSystems

open Set Filter Arithmetic ArithmeticOrbits TopologicalReturnTimes
open scoped Topology

variable {X : Type} [TopologicalSpace X] {T : X ≃ₜ X}

/-- No minimality assumption is needed for the local return theorem. -/
theorem arithmetic_returns (hT : IsNil X T) : ArithmeticSystem X T :=
  Components.returns Malcev.connected_return hT

theorem orbit_convergence (hT : IsNil X T) (x : X) :
    Tendsto (fun n : ℕ => T^[n] x) arithmeticFilter (𝓝 x) := by
  rw [tendsto_def]
  intro U hu
  obtain ⟨V,hV,hvo,hx⟩ := mem_nhds_iff.mp hu
  exact mem_of_superset (mem_arithmeticFilter.mpr (arithmetic_returns hT x V hvo hx))
    (fun _ h => hV h.2)

theorem syndetic_visits (hT : IsNil X T) (x : X) (U : Set X) (ho : IsOpen U) (hx : x ∈ U) :
    Syndetic (returnTimes T x U) :=
  syndetic_of_mem (mem_arithmeticFilter.mpr (arithmetic_returns hT x U ho hx))

/-- The one-orbit criterion in Section 4.1, using positive exponents. -/
theorem minimal_iff_dense_orbit [RegularSpace X] [Nonempty X] (hT : IsNil X T) :
    ForwardMinimal T ↔ ∃ x : X, Dense {y | ∃ n : ℕ, 0 < n ∧ T^[n] x = y} := by
  constructor
  · intro hm
    let x := Classical.arbitrary X
    refine ⟨x,dense_iff_inter_open.mpr ?_⟩
    intro U ho hn
    obtain ⟨n,hp,hu⟩ := hm x U ho hn
    exact ⟨_,hu,n,hp,rfl⟩
  · rintro ⟨x,hd⟩ y U ho ⟨z,hz⟩
    have h (v : X) : v ∈ hull T x := by
      refine closure_mono ?_ (hd v)
      rintro _ ⟨n,_,rfl⟩
      exact ⟨n,rfl⟩
    exact hit_open T x (orbit_convergence hT x) ho ⟨z,hz,h z⟩ (h y)

end NilBohr.NilSystems
