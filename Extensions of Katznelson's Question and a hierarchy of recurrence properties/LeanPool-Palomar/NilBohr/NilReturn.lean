module

public import NilBohr.MalcevInduction
public import NilBohr.ComponentsRoots
public import NilBohr.ComponentsReduction
public import NilBohr.ComponentsLift

/-! # Theorem 4.1, arithmetic neighborhoods in nilrotation return sets -/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open Arithmetic NilSystems NilSystems.Components Filter
open scoped Topology

theorem universal_return {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [Group.IsNilpotent H] [PathConnectedSpace H]
    (Γ : Subgroup H) [DiscreteTopology Γ] [CompactSpace (H ⧸ Γ)]
    (hl : LoopsContract H) (R : LocalRoots H) (g : ℕ → H)
    (h0 : g 0 = 1) (hg : PolynomialOrbit g) :
    Tendsto (fun n => (g n : H ⧸ Γ)) arithmeticFilter (𝓝 ((1 : H) : H ⧸ Γ)) := by
  obtain ⟨γ,hγ,ht⟩ := lifted Γ R (global_inj hl R) _ _ _ initial_test g (poly_nat hg) (fun _ => h0)
  apply ((QuotientGroup.continuous_mk (N := Γ)).continuousAt.tendsto.comp ht).congr
  intro n
  exact (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hγ n)).symm

theorem connected_return : ConnectedInput := by
  intro M _ f h0 hf
  obtain ⟨H,_,_,_,_,_,_,_,_,p,hl,hc,_,hs,hd,hk,_,⟨R⟩⟩ := cover_roots M
  obtain ⟨g,hg0,hp,he⟩ := PolynomialOrbit.lift hf h0 p hs
  have ht := universal_return (M.Γ.comap p) hl R g hg0 hp
  have hbase : cosetMap M.Γ p ((1 : H) : H ⧸ M.Γ.comap p) = ((1 : M.G) : M.G ⧸ M.Γ) := by
    change ((p 1 : M.G) : M.G ⧸ M.Γ) = _
    rw [map_one]
  apply (((coset_cont M.Γ p hc).tendsto' _ _ hbase).comp ht).congr
  intro n
  exact congrArg (QuotientGroup.mk : M.G → M.G ⧸ M.Γ) (he n)

theorem nil_return : Theorem41 IsNil :=
  Components.theorem41 connected_return

end NilBohr.Malcev
