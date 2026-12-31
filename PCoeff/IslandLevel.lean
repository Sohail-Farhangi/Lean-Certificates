module

public import PCoeff.IslandHolds
public import PCoeff.IslandClass
public import PCoeff.LineageScreening

/-! # Producing the paired level set with single-copy insertions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage

open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix
open PMix.Fixed.Peak PMix.Fixed.Clock PMix.Fixed.Radial.Plant PMix.Fixed.Return
open scoped Matrix
variable {n : ℕ}

open PMix.Fixed PMix.Fixed.Beds PMix.Fixed.Radial
variable {π : Equiv.Perm (Fin (n+2))} (C : Channeled π) (O : Origin C.row)
  {a p u : ℝ} {ι : Type} [Fintype ι]


variable (M : Margin C.row C.L C.R a) (F : Free (gauge C.cut M) p ι)
  (b : Parcel C) (Y : ℤ → Parcel C) {Q P : ℕ → ℕ} {K : ℕ} (V : Islands.Layout Q P K)

include V in
theorem level_test (nonflat : ¬Fixed.Order.Flat C.row) (ha : 0 < u)
    (hs : u < Defect.Room.fine (n+2) C.eps)
    (hf : ∀ i, F.item i ∈ Plant.safe (window C.cut C.standard (test C.row C.L C.R) u))
    (ht : Target C u b Y) (h : Screens C O M F (Islands.plan Y Q P)) :
    TestsFor C.cut M F (Islands.plan Y Q P) (O.levels u) := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,fun ω hω ↦ ?_⟩
  obtain ⟨hc,hz⟩ := hr ω hω
  apply island_holds C.cut M C.standard F Y V O ht.2.2.2 ω
  apply pm_left ha
  intro z he'
  apply pm_words C O nonflat he'.1 (he'.2.trans hs) (build_eq F _ ω) hc hz
  intro v Z hv
  have hd := safe_down C.cut C.standard he'.2
  rcases Islands.classify Y V (fun i hi ↦ hd (ht.2.1 i hi)) (f:=F.item ∘ ω)
    (fun _ ↦ hd (hf _)) hv with h|⟨s,h⟩
  · exact unroll_safe C.cut C.standard _ h
  have he : Z = fun t ↦ Y (-s+t) := funext fun t ↦
    (h t).trans (congrArg Y (by omega))
  rw [he]
  exact unroll_clear_move C.cut C.standard _ (ht.2.2.1 z he') _

end PMix.Lineage
