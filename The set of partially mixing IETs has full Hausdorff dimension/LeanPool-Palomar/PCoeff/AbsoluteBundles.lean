module

public import PCoeff.AbsoluteFinite
public import PCoeff.AbsoluteSpread
public import PCoeff.AbsoluteDual
public import PCoeff.GroupingWide
public import PCoeff.PlantSlot

/-! # Growth for arbitrary finite alphabets of bundles -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}

open PMix.Fixed.Return PMix.Marker
variable {A J : List (Arrow (Fin k))} (C : Cut p A J)

open PMix.Fixed.Radial.Plant
variable {ι : Type} {δ : ℝ} {d : ℕ}


def bundle (f : ι → Bundle (Gaps p A J)) (i : ι) :=
  B.down (product ℝ (spell (f i).word))

include C

theorem bundle_eq (hp : p.Valid) (f : ι → Bundle (Gaps p A J)) (i : ι) :
    B.bundle f i = multiply B.mat (List.ofFn (f i).word) :=
  (B.reduced C hp _).symm

theorem bundle_lattice (hp : p.Valid) (f : ι → Bundle (Gaps p A J)) (i : ι) :
    LatticeAction (B.bundle f i) := B.walk_lattice hp (C.loop _)

theorem bundle_growth (hp : p.Valid) (hl : B.Lit J) (hk : 4 ≤ B.dim)
    (hd : 0 < δ) (ha : ∀ i : Gaps p A J, Admissible δ (B.mat i))
    (f : ι → Bundle (Gaps p A J)) : PMix.Lineage.Growth (B.bundle f) δ := by
  refine ⟨hd,hk,fun i ↦ ?_,fun i j ↦ ?_⟩
  · rw [B.bundle_eq C hp]
    exact Admissible.words ha _
  rw [B.bundle_eq C hp]
  have hn : 0 < (List.ofFn (f i).word).length := by
    rw [List.length_ofFn]
    exact (f i).pos
  cases he : List.ofFn (f i).word with
  | nil => rw [he,List.length_nil] at hn; omega
  | cons z w =>
    change 2 ≤ Wedge.total ((B.mat z * multiply B.mat w).row j)
    rw [Wedge.row_mul]
    apply le_trans _ ((Admissible.words ha w).inc ((ha z).nonneg j))
    exact le_trans (by exact_mod_cast (show 2 ≤ B.dim by omega)) (B.mat_grows C hp hl z j)

end Frame

end Absolute

end PMix.Fixed
