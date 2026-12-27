module
public import Revision.XVVanishing

/-! One filter works for the entire rational root ideal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

variable {B : Type} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [CompactSpace B] {g : R} {p : R → B} {d : ℕ}

theorem substitutions (hp : Additive.Fits d p) (h0 : p 0 = 0)
    (hg : 0 < g.natDegree) (hs : IsCoprime g (Polynomial.derivative g)) :
    ∃ w : Filter R, w.NeBot ∧ ∀ q, g ∣ q →
      Tendsto (fun b => p (q.comp (Additive.param g b))) w (𝓝 0) := by
  classical
  let W : Filter R :=
    { sets := {U | ∃ D : Finset R, ∃ V ∈ 𝓝 (0:B), ∀ b,
          (∀ q ∈ D, g ∣ q → p (q.comp (Additive.param g b)) ∈ V) → b ∈ U}
      univ_sets := ⟨∅,Set.univ,Filter.univ_mem,fun _ _ => Set.mem_univ _⟩
      sets_of_superset := by
        rintro _ _ ⟨D,V,hv,h⟩ e
        exact ⟨D,V,hv,fun b hb => e (h b hb)⟩
      inter_sets := by
        rintro _ _ ⟨D,V,hv,h⟩ ⟨D',V',hv',h'⟩
        refine ⟨D ∪ D',V ∩ V',inter_mem hv hv',fun b hb => ⟨h b ?_,h' b ?_⟩⟩
        · exact fun q hq e => (hb q (Finset.mem_union_left _ hq) e).1
        exact fun q hq e => (hb q (Finset.mem_union_right _ hq) e).2 }
  refine ⟨W,?_,fun q hq U hu => ?_⟩
  · rw [Filter.neBot_iff]
    intro h
    have h' : ∅ ∈ W := by rw [h]; simp
    obtain ⟨D,V,hv,e⟩ := h'
    obtain ⟨b,hb⟩ := simultaneous_near hp h0 hg hs D V hv
    exact e b hb
  exact ⟨{q},U,hu,fun b hb => hb q (Finset.mem_singleton_self _) hq⟩

end Katznelson.Layers
end
