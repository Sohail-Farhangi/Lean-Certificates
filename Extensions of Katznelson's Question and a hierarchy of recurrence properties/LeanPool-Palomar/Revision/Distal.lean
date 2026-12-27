module
public import Revision.Rank

/-! Distality from the metric-on-fibers definition; proximity is tested on pairs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology


def Distal {X : Type} [TopologicalSpace X] (T : System X) :=
  ∀ x y z, (z,z) ∈ closure (Set.range (fun i => (T i x,T i y))) → x = y

theorem rank_distal {n : ℕ} {X : Type} [TopologicalSpace X] {T : System X}
    (h : RankLE n T) : Distal T := by
  induction n generalizing X with
  | zero =>
    rw [RankLE] at h
    exact fun x y _ _ => h.elim x y
  | succ n ih =>
    rw [RankLE] at h
    obtain ⟨Y,τ,_,_,S,π,⟨hp,_,ht,d,hd⟩,hs⟩ := h
    intro x y z hz
    let O := Set.range fun i => (T i x,T i y)
    have hπ : Set.MapsTo (fun p : X × X => (π p.1,π p.2)) O
        (Set.range fun i => (S i (π x), S i (π y))) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨i,Prod.ext (ht _ _).symm (ht _ _).symm⟩
    have he := ih hs (π x) (π y) (π z)
      (hπ.closure ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd)) hz)
    have hf : closure O ⊆ {p : X × X | π p.1 = π p.2} := by
      refine closure_minimal ?_ (isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd))
      rintro _ ⟨i,rfl⟩
      exact (ht i x).trans ((congrArg (S i) he).trans (ht i y).symm)
    have hd' : Set.MapsTo (Function.uncurry d) O {d x y} := by
      rintro _ ⟨i,rfl⟩
      exact hd.isom i x y he
    have h₀ := hd'.closure_of_continuousOn (hd.cont.mono hf) hz
    rw [closure_singleton,Set.mem_singleton_iff,Function.uncurry_apply_pair,hd.self] at h₀
    exact of_not_not fun hne => (hd.pos _ _ he hne).ne h₀

end Katznelson.Drive
end
