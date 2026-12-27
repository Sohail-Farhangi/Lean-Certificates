module
public import Revision.XQSwap
public import Revision.XQFill

/-! All highest-degree labels after recentering fit in the nonlinear family's old weight. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

theorem top_labels {M : Multiset Badge} (h : Proper F)
    (hc : Covers M (above F 1)) (hb : b ∈ F) (he : 1 < b.natDegree)
    (ht : ∀ p ∈ F, p.natDegree ≤ b.natDegree) (k : ℤ) :
    Covers (M.map (swapTop (bend b k)))
      (above (chop (insert 0 F) {k} (bend b k)) (b.natDegree-1)) := by
  intro r hr
  obtain ⟨h',hd⟩ := upper.mp hr
  obtain ⟨hn,p,hp,j,hj,rfl⟩ := chop_mem.mp h'
  have hj' := Finset.mem_singleton.mp hj
  subst j
  have hs : (bend b k).natDegree ≤ (bend p k - bend b k).natDegree := by
    rw [bend_degree]
    omega
  apply Multiset.mem_map.mpr
  have ha : p.natDegree ≤ b.natDegree := by
    rcases Finset.mem_insert.mp hp with rfl|hp
    · simp
    exact ht _ hp
  rcases ha.eq_or_lt with ha|ha
  · have hp' : p ∈ F := (Finset.mem_insert.mp hp).resolve_left (by
      intro h0; rw [h0,natDegree_zero] at ha; omega)
    refine ⟨label (bend p k),?_,(moved_top (by rw [bend_degree,bend_degree,ha]) hs hn).symm⟩
    rw [bend_label (nonconstant h hp')]
    exact hc _ (upper.mpr ⟨hp',ha.symm ▸ he⟩)
  refine ⟨label (bend b k),?_,(moved_low (p:=bend p k) (b:=bend b k)
    (by rw [bend_degree,bend_degree]; exact ha)).symm⟩
  rw [bend_label (nonconstant h hb)]
  exact hc _ (upper.mpr ⟨hb,he⟩)


end Katznelson.Progression
end
