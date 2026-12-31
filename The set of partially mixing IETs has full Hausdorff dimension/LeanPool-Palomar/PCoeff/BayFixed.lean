module

public import PCoeff.BayRise

/-! # Fixed and rising heights on the two parts of the losing row -/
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

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

namespace Rise
variable (h : Rise p i j A B C D₁ x z y v d)
include h


theorem stable (hm : m ∈ C.toFinset) : height p v m = height p z m := by
  refine h.fixed m ?_
  rw [List.mem_append,List.mem_singleton]
  rintro (hh|rfl)
  · have ht := List.mem_toFinset.mpr hh
    rw [h.rows.right.2.1] at ht
    exact (Finset.mem_sdiff.mp ht).2 hm
  exact h.rows.right.2.2.2.1 (List.mem_toFinset.mp hm)

theorem constant : height p v i = height p z i := by
  refine h.fixed i ?_
  rw [List.mem_append,List.mem_singleton]
  rintro (hh|hh)
  · have ht := List.mem_toFinset.mpr hh
    rw [h.rows.right.2.1] at ht
    have he := (Finset.mem_sdiff.mp ht).1
    simp [Basin.outer] at he
  exact h.rows.different hh

theorem gain : height p v j = height p z j + height p z i :=
  h.rose j (by simp)

theorem increased (hc : z ∈ cone p) (m : Fin k) : height p z m ≤ height p v m := by
  by_cases hh : m ∈ D₁++[j]
  · rw [h.rose m hh]
    exact le_add_of_nonneg_right (height_nn hc _)
  exact (h.fixed m hh).symm.le

theorem farther (hc : z ∈ cone p) (hm : m ∈ Basin.outer i j) (hn : m ∉ C.toFinset) :
    height p z i ≤ height p v m := by
  have hh : m ∈ D₁ := List.mem_toFinset.mp (by
    rw [h.rows.right.2.1]; exact Finset.mem_sdiff.mpr ⟨hm,hn⟩)
  rw [h.rose m (List.mem_append_left _ hh)]
  exact le_add_of_nonneg_left (height_nn hc _)

theorem sums (hs : S ⊆ Basin.outer i j) : Plume.gather S v = Plume.gather S z := by
  rw [Plume.gather_at,Plume.gather_at]
  refine Finset.sum_congr rfl fun m hm ↦ h.same' m ?_
  have he := hs hm
  simp [Basin.outer] at he
  exact he.2

theorem low : dn p v i = dn p z i := by
  rw [dn,dn,← h.rows.away.sum h.rows.valid.2.1,← h.rows.away.sum h.rows.valid.2.1,
    h.sums h.rows.right.1]

theorem high : Suspend.up p v j = Suspend.up p z j := by
  rw [Suspend.up,Suspend.up,← h.rows.home.sum h.rows.valid.1,← h.rows.home.sum h.rows.valid.1,
    h.sums h.rows.left.1]

end Rise

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
