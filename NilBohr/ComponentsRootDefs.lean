module

public import NilBohr.ComponentsDefs

/-! # Local squaring at the identity of a topological group -/

@[expose] public section
namespace NilBohr.NilSystems.Components

open Filter Set
open scoped Topology

/-- A continuous inverse to squaring on a neighborhood of the identity.
Repeated application shrinks the whole neighborhood uniformly. -/
structure LocalRoots (G : Type) [Group G] [TopologicalSpace G] where
  U : Set G
  s : G → G
  ho : IsOpen U
  h1 : (1 : G) ∈ U
  cont : ContinuousOn s U
  maps : Set.MapsTo s U U
  sq : ∀ x ∈ U, s x * s x = x
  inj : U.InjOn (fun x => x * x)
  shrink : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ n : ℕ in atTop, Set.MapsTo (s^[n]) U V

end NilBohr.NilSystems.Components
