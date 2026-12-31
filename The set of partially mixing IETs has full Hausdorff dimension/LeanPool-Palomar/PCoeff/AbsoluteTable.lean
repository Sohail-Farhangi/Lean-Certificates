module

public import PCoeff.AbsoluteBundles
public import PCoeff.PlantSupply
public import PCoeff.GroupingCost
public import PCoeff.GroupingSeparation

/-! # Forcing all grouped products from a finite set of ordinary letters -/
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


open scoped Classical

def table (F : Finset (Gaps p A J)) (d : ℕ) : Finset (Block p A J d) :=
  Finset.univ.image fun w : Fin d → F ↦ fun i ↦ (w i).val

theorem table_mem {F : Finset (Gaps p A J)} (w : Block p A J d)
    (hw : w ∈ table F d) (i : Fin d) : w i ∈ F := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
  exact (v i).property

variable {a₀ p₀ : ℝ} [Fintype ι]

theorem table_chunk (hp : p.Valid) (M : Margin p A J a₀) {F : Finset (Gaps p A J)}
    (D : Free (gauge C M) p₀ ι) (h : Return.offers C M D (table F d)) (w : Chunk F d) :
    ∃ j, B.bundle D.item j = chunk (fun i : F ↦ B.mat i.val) d w := by
  obtain ⟨l,hl⟩ := w
  subst d
  let v : Block p A J l.length := fun i ↦ (l.get i).val
  obtain ⟨j,hj⟩ := h.2 v (Finset.mem_image.mpr ⟨l.get,Finset.mem_univ _,rfl⟩)
  refine ⟨j,?_⟩
  rw [B.bundle_eq C hp,hj]
  have hv : List.ofFn v = l.map Subtype.val := by
    exact (List.map_ofFn (f:=l.get) (g:=Subtype.val)).symm.trans
      (congrArg (List.map Subtype.val) (List.ofFn_get l))
  rw [hv,chunk,multiply,List.map_map]
  rfl

end Frame

end Absolute

end PMix.Fixed
