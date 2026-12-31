module

public import PCoeff.MosaicExcursion
public import PCoeff.MosaicRate
public import PCoeff.MosaicUnchanged
public import PCoeff.OrderMarks

/-! # A fixed bridge and its long return words -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)


structure Bridge (p : Rows (Fin k)) (A J : List (Arrow (Fin k))) (I : Marks p) where
  front : List (Arrow (Fin k))
  pad : Pad p I.b front
  pos : ∀ i j, 0 < product ℝ front i j
  gap : ℕ → Block p A J 1
  middle : ℕ → List (Arrow (Fin k))
  grow : ∀ n, growsAt p I.b (I.B++[I.a]) (2*n) (middle n)
  form : ∀ n, spell (gap n) = front ++ (middle n ++ A)

include C in
theorem exists_bridge (hc : Clean (A++J)) (I : Marks p) : Nonempty (Bridge p A J I) := by
  obtain ⟨l,hl⟩ := buffer (rail_of I.axis) (U := []) (L := I.a::I.A) I.axis.2.2.1
  obtain ⟨h₁,h₂⟩ := left_pad C I.axis hl
  choose H q hq hf using fun n ↦ excursion C hc I.axis hl (2*n)
  exact ⟨⟨_,h₁,h₂,H,q,hq,hf⟩⟩

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

def head (_Z : Bridge p A J I) (x : Space k) : Space k := product ℝ A *ᵥ x
def suspended (Z : Bridge p A J I) (y : Space k) : Space k := undo Z.front y
def sized (Z : Bridge p A J I) (n : ℕ) (x : Space k) :=
  stretch p I.b (2*n) (Z.head x)

theorem actual (n : ℕ) (x : Space k) :
    scene (Z.gap n) x = product ℝ Z.front *ᵥ Z.sized n x := by
  rw [scene,Z.form,product_append,product_append,← mulVec_mulVec,← mulVec_mulVec,
    stretch_eq I.axis (Z.grow n)]
  rfl

end Bridge

end Mosaic

end PMix.Fixed
