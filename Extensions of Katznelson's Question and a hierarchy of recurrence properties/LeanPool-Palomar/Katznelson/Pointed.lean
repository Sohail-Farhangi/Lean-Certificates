module
public import Katznelson.FlagRoot
public import Katznelson.LiftFamily
public import NilBohr.ComponentsRecognize
public import NilBohr.ComponentsReduction
public import Katznelson.ChartDimension

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff

/-- The data that remain after going to an open component, lifting to
its connected cover, and choosing lattice-adapted coordinates. -/
structure Frame (M : Nilrotation) where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [nil : Group.IsNilpotent G]
  p : G →* M.G
  localMap : IsLocalHomeomorph p
  [compact : CompactSpace (G ⧸ M.Γ.comap p)]
  [hausdorff : T2Space (G ⧸ M.Γ.comap p)]
  b : M.G
  hb : b ∈ M.Γ
  φ : G →* G
  hφ : Continuous φ
  rule : ∀ x, p (φ x) = b * p x * b⁻¹
  n : ℕ
  c : GridChart (M.Γ.comap p) n

attribute [instance] Frame.grp Frame.top Frame.tg Frame.nil Frame.compact Frame.hausdorff

variable {M : Nilrotation} (D : Frame M)

abbrev Frame.lattice := M.Γ.comap D.p

theorem Frame.rank : D.n ≤ Module.finrank ℝ M.E :=
  Cubical.chart_dimension M.E D.localMap D.c.e

theorem connected_frame {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group.IsNilpotent G] [ConnectedSpace G] [LocallyCompactSpace G] [T2Space G]
    (p : G →* M.G) (hp : IsLocalHomeomorph p)
    [DiscreteTopology (M.Γ.comap p)] [CompactSpace (G ⧸ M.Γ.comap p)]
    (R : LocalRoots G) (hi : Injective (fun x : G => x*x))
    (b : M.G) (hb : b ∈ M.Γ) (φ : G →* G) (hφ : Continuous φ)
    (he : ∀ x, p (φ x) = b * p x * b⁻¹) (u : G) :
    ∃ (D : Frame M) (v : D.G) (T : (D.G ⧸ D.lattice) ≃ₜ (D.G ⧸ D.lattice)),
      D.p v * D.b = p u * b ∧ (∀ x : D.G, T x = (↑(v * D.φ x) : D.G ⧸ D.lattice)) ∧
      CircleTower D.n _ T := by
  obtain ⟨a,ha,hc⟩ := lift_family p hp hb φ hφ he
  have : IsClosed ((M.Γ.comap p : Subgroup G) : Set G) := Subgroup.isClosed_of_discreteTopology
  obtain ⟨n,c,T,hT,ht⟩ := rational_flag a hc R hi u
  rw [ha] at hT
  let D : Frame M := {
    G := G, p := p, localMap := hp, b := b, hb := hb,
    φ := φ, hφ := hφ, rule := he, n := n, c := c }
  exact ⟨D,u,T,rfl,hT,ht⟩

end Katznelson.Flag
end
