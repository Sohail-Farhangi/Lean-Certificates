module
public import Revision.XVStep

/-! All powers for the rational ideal return simultaneously to the identity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G]
    {g : R} {u : Filter ℤ}

theorem simultaneous_returns (S : Tower G) (a : G) [u.NeBot] (hu : Good g u)
    (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g)) :
    ∃ v : Filter ℤ, v.NeBot ∧ Good g v ∧ ∀ q, g ∣ q →
      Tendsto (fun n => a ^ value q n) v (𝓝 1) := by
  have h (k : ℕ) : Reaches g a S k := by
    induction k with
    | zero =>
      obtain ⟨v,hv,he,z,hz⟩ := refine_limits (u:=u) a
      exact ⟨v,hv,hu.mono he,z,hz,by simp [S.begin']⟩
    | succ k ih => exact advance hg hs ih
  obtain ⟨v,hv,he,z,hz,hm⟩ := h S.d
  refine ⟨v,hv,he,fun q hq => ?_⟩
  have e := hm q hq
  rw [S.end',Subgroup.mem_bot] at e
  exact e ▸ hz q

end Katznelson.Layers
end
