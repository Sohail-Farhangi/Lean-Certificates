module

public import NilBohr.HKMLocalChart
public import NilBohr.ComponentsRootDefs

/-! # Local central extensions of topological groups -/

@[expose] public section
namespace NilBohr.HKM

open Function Filter
open scoped Topology

variable {G Q A ι : Type} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
    [AddCommGroup A] [TopologicalSpace A]

/-- The image of the compact central abelian group locally exhausts
the kernel. No global surjectivity of the projection is required. -/
structure LocalExtension (L : LocalChart A ι) (π : G →* Q) (k : Multiplicative A →* G) : Prop where
  hc : Continuous π
  ho : IsOpenMap π
  hk : Continuous k
  hi : Injective k
  hker : ∀ a, π (k a) = 1
  hcent : ∀ a g, k a * g = g * k a
  hloc : ∀ᶠ g in 𝓝 1, π g = 1 → ∃ a, k a = g
  section_exists : ∃ s : Q → G, s 1 = 1 ∧
    ∃ W ∈ 𝓝 (1:Q), ContinuousOn s W ∧ ∀ x ∈ W, π (s x) = x

end NilBohr.HKM
