module
public import Revision.XVAffines
public import Revision.XVFits

/-! Finite difference control on central limit phases; all limits are taken before projecting. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G]
    {g : R} {u : Filter ℤ}

def Limits (u : Filter ℤ) (a : G) (z : R → G) :=
  ∀ q, Tendsto (fun n => a ^ value q n) u (𝓝 (z q))

theorem value_zero (n : ℤ) : value 0 n = 0 := by simp [value]

theorem phase_fits [u.NeBot] (hu : Good g u) (S : Tower G)
    {a : G} {z : R → G} (hz : Limits u a z)
    (L : R →+ R) (hl : ∀ v, g ∣ L v)
    {K B : Type} [Group K] [AddCommGroup B]
    (π : G →* K) (j : B → K) (ji : Injective j)
    (j0 : j 0 = 1) (hj : ∀ x y, j (x-y) = j x * (j y)⁻¹) (p : R → B)
    (he : ∀ v, π (z (L v)) = j (p v)) : Additive.Fits (2^S.d) p := by
  apply finite_degree S π j ji j0 hj
  intro I _ _ v x
  let T : Finset I → R := fun A => L (x+∑ i ∈ A, v i)
  refine ⟨fun A => z (T A),?_,fun A => he _⟩
  apply (cube_closed S 1 (∅ : Finset I)).mem_of_tendsto
    (show Tendsto (fun n A => a ^ value (T A) n) u (𝓝 (fun A => z (T A))) from
      tendsto_pi_nhds.mpr fun A => hz _)
  exact (affine_shape hu L hl v x).mono fun n hn => embed_shape S 1 a hn


end Katznelson.Layers
end
