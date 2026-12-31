module

public import PCoeff.DuskAway
public import PCoeff.RegionRun

/-! # Simultaneous shrinkage forces one of finitely many alarms -/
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

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

theorem crowd (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (he : Ends p m n) (hm : m ∈ S) (hn : n ∈ S) (hw : w ∉ S)
    (hc : Close p x S b) : ¬Uncrowded p x b := by
  obtain ⟨i,hi⟩ := late p.top x hw
  obtain ⟨j,hj⟩ := late p.bottom x hw
  have ht : (Terminal p.top m ∧ Terminal p.bottom n) ∨
      (Terminal p.top n ∧ Terminal p.bottom m) := by
    obtain ⟨σ,A,B,rfl⟩ := he
    cases σ
    · exact Or.inl ⟨⟨A,rfl⟩,⟨B,rfl⟩⟩
    exact Or.inr ⟨⟨B,rfl⟩,⟨A,rfl⟩⟩
  have hd : ∃ y, diff p .top i j y ≠ 0 := by
    rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩
    · obtain ⟨_,h₁⟩ := ha.next hp.1 (fun t ↦ (hp.2.2 t).1) (late_ne hi hm)
      obtain ⟨_,h₂⟩ := hb.next hp.2.1 (fun t ↦ (hp.2.2 t).2) (late_ne hj hn)
      exact away hp ho h₁ h₂
    obtain ⟨_,h₁⟩ := ha.next hp.1 (fun t ↦ (hp.2.2 t).1) (late_ne hi hn)
    obtain ⟨_,h₂⟩ := hb.next hp.2.1 (fun t ↦ (hp.2.2 t).2) (late_ne hj hm)
    exact away hp ho h₁ h₂
  exact fun h ↦ (h i j hd).not_ge (hc .top i j hi hj)

theorem forces (h : Walk p l q) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (he : Ends p m n) (hx : Uncrowded p x b) (hw : Widths l x X)
    (hD : Speed.length l ≤ D) (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hi : i ∈ S) (hs : b < x i) (hj : j ∉ S)
    (hh : ∀ o ∈ S, X o ≤ b) (hg : ∀ o ∉ S, k*b ≤ δ * X o) :
    ∃ r, Reach p r ∧ ∃ σ i j, x ∈ Hazard.Span.alarm (diff r σ i j) p D δ := by
  by_contra! hn
  obtain ⟨hc,ht⟩ := necessary h hp hw (clear_of hD hn) hb hd hh hg
  have hm : m ∈ S := Classical.byContradiction fun h' ↦ hs.not_ge (ht _ _ he h' _ hi)
  have hn' : n ∈ S := Classical.byContradiction fun h' ↦ hs.not_ge (ht _ _ he.swap h' _ hi)
  exact crowd hp ho he hm hn' hj hc hx

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
