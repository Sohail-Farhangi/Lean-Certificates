module
public import Revision.XVSubstitute
public import Revision.XVPhase

/-! Composition along a filter of admissible substitutions preserves all congruences. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [Right G]
    {g : R} {u : Filter ℤ}

def compose (g : R) (u : Filter ℤ) (w : Filter R) :=
  w.bind (fun b => u.map (value (Additive.param g b)))

theorem compose_live [u.NeBot] (g : R) (w : Filter R) [w.NeBot] :
    (compose g u w).NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have he : ∀ᶠ _ in compose g u w, False := by simp [h]
  rw [compose,eventually_bind] at he
  obtain ⟨b,hb⟩ := he.exists
  obtain ⟨_,hx⟩ := hb.exists
  exact hx

theorem compose_good (hu : Good g u) (w : Filter R) : Good g (compose g u w) := by
  intro q hq m hm
  rw [compose,eventually_bind]
  exact Eventually.of_forall (fun b => mapped hu (Additive.param_allowed g b) q hq m hm)

variable {K : Type} [Group K] [TopologicalSpace K]

omit [CompactSpace G] [T2Space G] [Right G] in
theorem compose_limit (hu : Good g u) {a : G} {z : R → G} (hz : Limits u a z)
    (π : G →* K) (hπ : Continuous π) {w : Filter R} (q : R)
    (ht : Tendsto (fun b => π (z (q.comp (Additive.param g b)))) w (𝓝 1)) :
    Tendsto (fun n => π (a ^ value q n)) (compose g u w) (𝓝 1) := by
  rw [tendsto_def]
  intro U hU
  obtain ⟨V,hv,ho,he⟩ := mem_nhds_iff.mp hU
  change ∀ᶠ n in compose g u w, π (a ^ value q n) ∈ U
  rw [compose,eventually_bind]
  filter_upwards [ht.eventually (ho.eventually_mem he)] with b hb
  rw [eventually_map]
  filter_upwards [changed hu (Additive.param_allowed g b) q,
    ((hπ.tendsto _).comp (hz (q.comp (Additive.param g b)))).eventually
      (ho.eventually_mem hb)] with n hn hh
  rw [hn]
  exact hv hh


end Katznelson.Layers
end
