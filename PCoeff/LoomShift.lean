module

public import PCoeff.LoomSeen
public import PCoeff.LoomFlat

/-! # An orbit relabeling reproduces the original order -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}


theorem reproduce (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, Y i ∈ piece p.top x (F' i)) (hy : Function.Injective Y)
    (φ : Equiv.Perm α) (he : ∀ i j, p.iet x (Y i) ≤ p.iet x (Y j) → Y (φ i) ≤ Y (φ j)) :
    (p.bottom.flatMap (samples F' Y)).map φ = p.top.flatMap (samples F' Y) := by
  have h₁ := (once hp.2.1 F' Y).map φ.injective
  have h₂ := once hp.1 F' Y
  refine List.Perm.eq_of_pairwise (fun i j _ _ a b ↦ hy (le_antisymm a b))
    (List.pairwise_map.mpr ((output_order hp hx ha).imp fun h ↦ he _ _ h))
    (input_order hp hx ha) ((List.perm_ext_iff_of_nodup h₁ h₂).mpr ?_)
  intro i
  exact ⟨fun _ ↦ seen (fun j ↦ (hp.2.2 j).1) i,
    fun _ ↦ List.mem_map.mpr ⟨φ.symm i,seen (fun j ↦ (hp.2.2 j).2) _,φ.apply_symm_apply _⟩⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
