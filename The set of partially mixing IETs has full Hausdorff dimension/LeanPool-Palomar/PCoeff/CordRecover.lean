module

public import PCoeff.CordShallow
public import PCoeff.CordDetour

/-! # Recovering the interval between two prefix counts -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


theorem rowPrior (hn : (A++i::B).Nodup) :
    vector (prior i (A++i::B)) = vector A := by
  apply read_eq
  intro x
  rw [prior_span,← span_vector,suffix_position hn]

theorem recover (hn : W.Nodup) (hf : ∀ a, a ∈ W) (hh : W = A++i::V)
    (hu : vector (i::U) = vector (prior j W) - vector (prior i W)) :
    ∃ D E, V = D++j::E ∧ U.Perm D := by
  have hi := Arc.hit (i::U) (show i ∈ i::U from List.mem_cons_self)
  rw [hu,Pi.sub_apply,sub_pos] at hi
  have hz : 0 < position W (Pi.single i 1) j := by
    have hg := prior_span W (Pi.single i 1) j
    rw [single_dotProduct,one_mul] at hg
    rw [← hg]
    exact (counts_nn _ _).trans_lt hi
  subst W
  have hn' : i ∉ A := fun h ↦ hn.disjoint h List.mem_cons_self
  have hj : j ∈ V := by
    rcases List.mem_append.mp (hf j) with hj|hj
    · rw [position_in _ _ hj,pos_other _ hn'] at hz
      exact (lt_irrefl _ hz).elim
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [suffix_position hn] at hz
      have hv : spanLen A (Pi.single j (1:ℝ)) = 0 := by
        apply List.sum_eq_zero
        intro t ht
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
        exact Pi.single_eq_of_ne (show a ≠ j from fun e ↦ hn' (e ▸ ha)) _
      exact hz.ne hv.symm |>.elim
    exact hj
  obtain ⟨D,E,rfl,_⟩ := List.eq_append_cons_of_mem hj
  refine ⟨D,E,rfl,perm_of ?_⟩
  rw [rowPrior hn] at hu
  have he : A++i::(D++j::E) = (A++i::D)++j::E := by simp
  rw [he,rowPrior (he ▸ hn),append_vector,cons_vector i U,cons_vector i D] at hu
  exact add_left_cancel (a:=vector [i]) (hu.trans (by abel))

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
