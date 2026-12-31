module

public import PCoeff.SparkLeader

/-! # A second probe on one side or the other of a regular transition -/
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
namespace Spark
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

open Riding.Ports
variable {ε : ℝ}


def Probes (p : Rows (Fin k)) (x : Space k) (i : Fin k) (C : List (Fin k)) :=
  (∃ j ∈ C, spanLen C x < 2*x j ∧ ∃ m ∈ C, m ≠ j) ∨
  ∃ m, x m + position p.top x m = position p.top x i ∧ 2*x m ≤ spanLen C x

theorem probes (hk : 4 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hh : Riding.Ports.Principal p x z i j B C ε)
    (hg : cloudCost k 0 * ε < height p z i * spanLen C x) :
    Probes p x i C := by
  by_cases hv : (C.toFinset.erase j).Nonempty
  · obtain ⟨m,hm⟩ := hv
    obtain ⟨hn,he⟩ := Finset.mem_erase.mp hm
    exact .inl ⟨j,hh.seen,hh.close_width.2,m,List.mem_toFinset.mp he,hn⟩
  have hs := hh.isolated hv
  obtain ⟨U,V,he⟩ := hh.middle
  have hn : V ≠ [] := by
    rintro rfl
    apply hh.strict (by omega) ho hs
    intro y
    simpa [spanLen] using hh.middle_eq he y
  obtain ⟨D,m,rfl⟩  : ∃ D m, V = D ++ [m] := by
    clear he
    induction V using List.reverseRecOn with
    | nil => contradiction
    | append_singleton D m _ => exact ⟨D,m,rfl⟩
  obtain ⟨_,hi,_⟩ := hh.nodup he
  have hm : m ∈ D++[m] := by simp
  have h₀ := hh.top (l:=m) (by rintro rfl; contradiction) (hh.middle_after he hm)
  right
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
  apply le_of_lt
  apply lt_of_mul_lt_mul_left _ (height_nn hh.room i)
  linarith only [hg,h₀,hε,mul_le_mul_of_nonneg_right h₁ hε]

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
