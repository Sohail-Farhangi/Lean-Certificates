module

public import PCoeff.FabricBottom
public import PCoeff.DefectFloor

/-! # Seam identities and the actual return map -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


theorem chart : PMix.Zip.Chart B.H B.put B.d B.row B.w B.z :=
  ⟨B.live,B.above,B.below,fun _ _ h ↦ B.over h,fun _ _ _ _ h h' ↦ B.along h h',
    fun i _ ↦ B.west_top i,fun i _ ↦ B.west_bottom i⟩

theorem full (q : B.Points) : ∃ i, ∃ u ∈ Ico 0 (B.w i), ∃ y ∈ Ico 0 (B.r i),
    q = B.put (B.L i + u) y :=
  ⟨q.val.1.val.1,q.val.1.val.2,q.val.1.property,q.val.2,q.property,(B.put_inside q).symm⟩

theorem recover {a : ℝ} (ha : a ∈ piece B.row.top B.w i) (hy : y ∈ Ico 0 (B.r i)) :
    B.read (B.put a y) = (a,y) := by
  have he : a - B.L i ∈ Ico 0 (B.w i) :=
    ⟨sub_nonneg.mpr ha.1,by have ht : a < B.L i + B.w i := ha.2; linarith only [ht]⟩
  simpa using B.on_tile he hy

theorem inject (i j : Fin k) (a b y : ℝ) (ha : a ∈ piece B.row.top B.w i)
    (hb : b ∈ piece B.row.top B.w j) (hy : y ∈ Ico 0 (Suspend.height B.row B.z i))
    (he : B.put a y = B.put b 0) : a = b ∧ y = 0 := by
  rw [Defect.height_roof] at hy
  have ht := congrArg B.read he
  rwa [B.recover ha hy,B.recover hb ⟨le_rfl,B.live _⟩,Prod.mk.injEq] at ht

end Sheet

end Fabric

end PMix.Fixed
