module

public import PCoeff.RegionWord

/-! # The one-lap comparison equals the whole terminal piece -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}


theorem counts_nn (A : List (Fin k)) (i : Fin k) : 0 ≤ vector A i := by
  induction A with
  | nil => simp [vector]
  | cons j A ih =>
    rw [cons_vector,vector_one,Pi.add_apply]
    refine add_nonneg ?_ ih
    by_cases h : i = j <;> simp [h]

theorem good_one (hp : p.Valid) (hs : Simple p) (ht : p.top = A ++ [w])
    (hz : ∀ m, 0 < height p z m) (hx : ∀ m, 0 < x m)
    (he : p.jump x w = -d) (hd : 0 ≤ d) :
    good p x (Pi.single w 1) (-d) = piece p.top x w := by
  ext t
  simp only [good,Set.mem_ofPred_eq,Edge.first,Edge.last,neg_neg,
    max_eq_right (neg_nonpos.mpr hd),max_eq_left hd,sub_zero]
  constructor
  · rintro ⟨_,_,u,hu,hv,hw⟩
    obtain ⟨i,L,rfl⟩ := List.exists_cons_of_ne_nil hu
    change row p (_ - _) = 0 at hw
    rw [map_sub,sub_eq_zero] at hw
    have hc := Shape.ray hp hs (Or.inl ht) hz
      (x:=vector (i::L)) (c:=1) (fun j ↦ counts_nn _ _)
      (by rwa [one_smul])
    rw [one_smul,cons_vector,vector_one] at hc
    have hi : i = w := by
      by_contra h
      have hn : 0 ≤ vector L i := counts_nn _ _
      have hi := congrFun hc i
      simp [h] at hi
      linarith
    subst i
    exact hv.1
  intro hh
  have hh' : p.iet x t = t - d := by
    have hj : p.iet x t = t + p.jump x w := hp.iet_apply hx hh
    rw [hj,he,sub_eq_add_neg]
  refine ⟨piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx w hh,hh' ▸ hp.iet_mem hx hh,
    [w],by simp,⟨hh,hh'⟩,?_⟩
  rw [vector_one,sub_self]
  exact map_zero (row p)

end Hinge

end Prism
end PMix.Fixed
