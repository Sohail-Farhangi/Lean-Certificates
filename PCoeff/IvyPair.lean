module

public import PCoeff.IvyDuel
public import PCoeff.TideRows
public import PCoeff.BendWord

/-! # The two-flag estimate across a return -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Ivy
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Tide
variable {J L : List (Arrow (Fin k))} {Y : Fin k → ℝ}


open Shape

theorem top (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ 1)
    (hv : product ℝ (l++J) *ᵥ v = product ℝ l *ᵥ z)
    (hg : rim p x f s ≤ |s|) (hij : i ∉ itinerary J j) (hy : |s| ≤ Y j) :
    min (Suspend.up q z i) (Suspend.up r v j) * min (y i) |s| ≤ volumeLoss p x f s := by
  have h₁ : product ℝ (l++J) *ᵥ v ∈ cone p := by rwa [hv]
  have h₂ : ∀ i, height p (product ℝ (l++J) *ᵥ v) i ≤ 1 := by rwa [hv]
  have h₃ := duel (report h hp hw hz ht _) h hl hY hw'
    (report (h.append hl) hp hw' h₁ h₂ _) (cone_walk (h.append hl) hp h₁)
    hp hw (cone_walk h hp hz) zero_le_one hg hij
  rwa [min_eq_right hy,add_sub_cancel_right,one_mul] at h₃

theorem pair (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hz : z ∈ cone p) (ht : ∀ i, height p z i ≤ 1)
    (hg : rim p x f s ≤ |s|) (hij : i ∉ itinerary J j) (hy : |s| ≤ Y j) :
    let u := undo l z
    let v := undo (l++J) z
    min (Suspend.up q u i) (Suspend.up r v j) * min (y i) |s| ≤ volumeLoss p x f s ∧
    min (dn q u i) (dn r v j) * min (y i) |s| ≤ volumeLoss p x f s := by
  let u := undo l z
  let v := undo (l++J) z
  have hu : product ℝ l *ᵥ u = z := cancel h z
  have hv : product ℝ (l++J) *ᵥ v = product ℝ l *ᵥ u := (cancel (h.append hl) z).trans hu.symm
  refine ⟨Ivy.top h hp hw hl hY hw' (by rwa [hu]) (by rwa [hu]) hv hg hij hy,?_⟩
  have ha : product ℝ (l.map Mirror.change) *ᵥ (-u) ∈ cone (turn p) := by
    rw [Mirror.mat,Matrix.mulVec_neg,hu,cone,Set.mem_ofPred,Mirror.upper,Mirror.lower]
    exact ⟨hz.2,hz.1⟩
  have hb : ∀ i, height (turn p) (product ℝ (l.map Mirror.change) *ᵥ (-u)) i ≤ 1 := by
    rw [Mirror.mat,Matrix.mulVec_neg,hu,Mirror.vertical]
    exact ht
  have hc : rim (turn p) x f (-s) ≤ |-s| := by
    rw [rim,Mirror.matched hp hw.positive,abs_neg]
    rwa [rim_both hp hw.positive] at hg
  have h₁ := Mirror.widths (h.append hl) hw'
  rw [List.map_append] at h₁
  have h₂ : product ℝ (l.map Mirror.change ++ J.map Mirror.change) *ᵥ (-v) =
      product ℝ (l.map Mirror.change) *ᵥ (-u) := by
    rw [← List.map_append,Mirror.mat,Mirror.mat,Matrix.mulVec_neg,Matrix.mulVec_neg,hv]
  have h₃ : i ∉ itinerary (J.map Mirror.change) j := by
    rwa [Gate.Bay.Bend.word,List.mem_reverse]
  have h₄ := Ivy.top (Mirror.walk h) (valid_turn hp) (Mirror.widths h hw)
    (Mirror.walk hl) (Mirror.widths hl hY) h₁ ha hb h₂ hc h₃ (by rwa [abs_neg])
  rwa [Mirror.upper,Mirror.upper,abs_neg,volumeLoss,Mirror.matched hp hw.positive] at h₄

end Ivy
end RankBand
end PMix.Fixed
