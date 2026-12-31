module

public import PCoeff.PierInherit

/-! # How to exclude an initial low terminal before a sweep -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


theorem initial (hq : q = orient σ (A++[i]) (B++i::((C++[j])++V)))
    (ht : ∀ m ∈ V, y m < d) (hi : lit v i d R) (hj : lit v j d R) :
    ¬ nearby q y v d R := by
  cases V using List.reverseRecOn with
  | nil =>
    exact away (j:=j) hi ⟨σ,A,B++i::C,by simpa [List.append_assoc] using hq⟩ fun _ ↦ hj
  | append_singleton W m =>
    exact away (j:=m) hi ⟨σ,A,B++i::((C++[j])++W),by
      simpa [List.append_assoc] using hq⟩ fun hh ↦ ((ht _ (by simp)).not_ge hh).elim

theorem away_of_free (ha : ¬ rival q i d y) (hi : lit v i d R) :
    ¬ nearby q y v d R := by
  rintro ⟨m,n,h,hm,hn⟩
  exact ha ⟨m,n,by rintro rfl; contradiction,h,hm⟩

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
