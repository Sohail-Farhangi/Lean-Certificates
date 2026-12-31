module

public import PCoeff.MosaicBridge
public import PCoeff.WingTarget

/-! # A one-gap central block and its two boundary coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}


def singleGap (S : Shining π) (H : Block S.row S.L S.R 1) : Box S := ⟨1,Nat.one_pos,H⟩

theorem read_gap {H : Block S.row S.L S.R 1} {Y : ℤ → Box S}
    (h : Y 0 = singleGap S H) :
    unroll Y 0 = H 0 ∧ seam Y 1 = 1 ∧ (Y 0).len = 1 := by
  have h₀ := unroll_read Y 0 ⟨0,(Y 0).pos⟩
  have h₁ := seam_step Y 0
  simp only [seam_zero,Int.natCast_zero,zero_add] at h₀ h₁
  rw [h] at h₁
  have he : (Y 0).word ⟨0,(Y 0).pos⟩ = H 0 :=
    congrArg (fun w : Box S ↦ w.word ⟨0,w.pos⟩) h
  exact ⟨h₀.trans he,h₁,by rw [h]; rfl⟩

theorem exact_gap {H : Block S.row S.L S.R 1}
    (hw : ∃ f, Wins H u x y f)
    (hh : ∀ d ∈ Ioo (0:ℝ) u, ∀ f, ¬ Wins H d x y f) :
    Exact (singleGap S H) x y u := by
  intro Y h hx hy
  obtain ⟨h₁,h₂,h₃⟩ := read_gap h
  have he (d) : detects S.toChanneled Y d 0 ↔ ∃ f, Wins H d x y f := by
    change test S.row S.L S.R d (unroll Y 0)
      (future S.cut (unroll Y) (0+1)) (pastAt S.cut S.standard (unroll Y) 0) ↔ _
    change future S.cut (unroll Y) (seam Y 1) = x at hx
    change pastAt S.cut S.standard (unroll Y) (seam Y 0) = y at hy
    rw [h₂] at hx
    rw [seam_zero] at hy
    rw [h₁,zero_add,hx,hy,mem_test]
  refine ⟨⟨0,(he _).mpr hw⟩,fun d hd j hj ↦ ?_⟩
  have hz : (j.val:ℤ) = 0 := by omega
  rw [hz,he] at hj
  obtain ⟨f,hf⟩ := hj
  exact hh _ hd _ hf

end Mosaic

end PMix.Fixed
