module

public import PCoeff.SparkProbes
public import PCoeff.TorchHigh
public import PCoeff.LiltEither

/-! # There is a predecessor separated from both ends of the gap -/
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


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Bell
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}


theorem inspect (hk : 4 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hh : Riding.Ports.Principal p x z i j B C ε)
    (hg : cloudCost k 0 * ε < height p z i * spanLen C x)
    (hc : ∀ m, b < x m) :
    ∃ m, position p.top x m + x m = position p.top x i ∧ b < spanLen C x - x m := by
  obtain ⟨U,V,he⟩ := hh.middle
  by_cases hn : V = []
  · subst V
    have h₀ (y) : position p.top y j + y j = position p.top y i := by
      simpa [PMix.Zip.L,spanLen] using (hh.middle_eq he y).symm
    have hS : (C.toFinset.erase j).Nonempty := by
      by_contra hs
      exact hh.strict (by omega) ho (hh.isolated hs) (fun y ↦ (h₀ y).symm)
    obtain ⟨m,hm⟩ := hS
    have hj := List.mem_toFinset.mpr hh.seen
    have h₁ := Finset.single_le_sum (f:=x) (s:=C.toFinset.erase j)
      (fun o _ ↦ (hh.pos o).le) hm
    have h₂ := Finset.sum_erase_add C.toFinset x hj
    rw [List.sum_toFinset _ hh.suffix_list.1] at h₂
    exact ⟨j,h₀ x,by unfold spanLen; linarith only [hc m,h₁,h₂]⟩
  obtain ⟨D,m,rfl⟩  : ∃ D m, V = D ++ [m] := by
    clear he
    induction V using List.reverseRecOn with
    | nil => contradiction
    | append_singleton D m _ => exact ⟨D,m,rfl⟩
  obtain ⟨_,hi,_⟩ := hh.nodup he
  have hm : m ∈ D++[m] := by simp
  have h₀ := hh.top (l:=m) (by rintro rfl; contradiction) (hh.middle_after he hm)
  refine ⟨m,?_,?_⟩
  · have ht : p.top = ((U++j::D)++m::[i]) := by rw [he]; simp
    have h₁ := hh.last.valid.1
    rw [ht] at h₁ ⊢
    rw [suffix_position h₁,show (U++j::D)++m::[i] = ((U++j::D)++[m])++[i] by simp]
    rw [show (U++j::D)++m::[i] = ((U++j::D)++[m])++[i] by simp] at h₁
    rw [suffix_position h₁,spanLen_append]
    simp [spanLen]
    ring
  have hε := hh.toDeal.positive
  have h₁ : (4:ℝ) ≤ k := by exact_mod_cast hk
  unfold cloudCost at hg
  have hm' := hc m
  apply lt_of_lt_of_le hm'
  rw [le_sub_iff_add_le,← two_mul]
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ (height_nn hh.room i)
  linarith only [hg,h₀,hε,mul_le_mul_of_nonneg_right h₁ hε]

end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
