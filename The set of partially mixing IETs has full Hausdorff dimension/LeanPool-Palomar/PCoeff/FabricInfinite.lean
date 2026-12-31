module

public import PCoeff.FabricMany
public import PCoeff.TriadRegion

/-! # An infinite component at every point, including the seams -/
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

open PMix.Sectors.Motion Defect
variable {s v : ℝ}

variable (hn : ¬Order.Flat B.row) (hs : Edge.Separated B.row (height B.row B.z))
  (hd : Order.Distinct B.row B.b B.w B.d)
include hn hs hd


theorem many (q : B.Points) : (B.componentAt q).Infinite := by
  obtain ⟨i,x,hx,y,hy,rfl⟩ := B.full q
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_pos.mpr hx.2)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (sub_pos.mpr hy.2)
  have h₁ : x+a ∈ Ioo 0 (B.w i) :=
    ⟨add_pos_of_nonneg_of_pos hx.1 ha,by linarith only [ha']⟩
  have h₂ : y+b ∈ Ioo 0 (B.r i) :=
    ⟨add_pos_of_nonneg_of_pos hy.1 hb,by linarith only [hb']⟩
  let e := (B.H.move a).trans (B.V.move b)
  have he : Acts B.action e :=
    (B.east.act ⟨a,SubfieldClass.ratCast_mem B.field a⟩).trans
      (B.north.act ⟨b,SubfieldClass.ratCast_mem B.field b⟩) B.shifts
  have ht : (B.componentAt (e (B.put (B.L i+x) y))).Infinite := by
    rw [show e (B.put (B.L i+x) y) =
        B.V.move b (B.H.move a (B.put (B.L i+x) y)) from rfl,
      B.along hx (Ioo_subset_Ico_self h₁) hy,B.up]
    exact B.many_inside hn hs hd h₁ h₂
  intro hf
  apply ht
  apply (hf.image e).subset
  intro p hp
  have hg := he.symm.push B.shifts hp
  rw [Equiv.symm_apply_apply] at hg
  exact ⟨_,hg,e.apply_symm_apply _⟩

end Sheet

end Fabric

end PMix.Fixed
