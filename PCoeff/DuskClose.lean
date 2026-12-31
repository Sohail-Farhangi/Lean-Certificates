module

public import PCoeff.DuskLate

/-! # The difference of exterior endpoints through a block of internal victories -/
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

def Close (p : Rows (Fin k)) (x : Fin k → ℝ) (S : Finset (Fin k)) (b : ℝ) :=
  ∀ σ i j, Late (p.winning σ) x S i → Late (p.losing σ) x S j →
    |tip (p.losing σ) x j - tip (p.winning σ) x i| ≤ k*b

theorem close_of_small (hp : p.Valid) (hx : ∀ m, 0 < x m)
    (hb : 0 ≤ b) (hh : ∀ m ∈ S, x m ≤ b) : Close p x S b := by
  intro σ i j hi hj
  have ht := tail_bound (hp.winning _) hx hi hb hh
  have hu := tail_bound (hp.losing _) hx hj hb hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem stationary (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hi : e.winner ∈ S) (hj : e.loser ∈ S) (σ : Side) (m) (hm : m ∉ S) :
    tip (q.winning σ) y m = tip (p.winning σ) x m ∧
    tip (q.losing σ) y m = tip (p.losing σ) x m := by
  have h := he.cuts hp hw
  have hn := hw.2.2.2 m (fun h ↦ hm (h.symm ▸ hi))
  have h₀ := h.win m
  have h₁ := h.lose m (fun h ↦ hm (h.symm ▸ hj))
  unfold tip
  rw [hn]
  cases σ <;> cases hh : e.side <;> simp [hh,Rows.winning,Rows.losing] at h₀ h₁ ⊢ <;>
    exact ⟨by assumption,by assumption⟩

theorem Close.keep (hc : Close q y S b) (he : Step p e q) (hp : p.Valid)
    (hw : WidthStep e x y) (hi : e.winner ∈ S) (hj : e.loser ∈ S) : Close p x S b := by
  intro σ i j hm hn
  have ht := stationary he hp hw hi hj σ
  rw [← (ht i hm.1).1,← (ht j hn.1).2]
  refine hc σ i j ⟨hm.1,fun o ho ↦ ?_⟩ ⟨hn.1,fun o ho ↦ ?_⟩
  · rw [(ht o ho).1,(ht i hm.1).1]
    exact hm.2 o ho
  rw [(ht o ho).2,(ht j hn.1).2]
  exact hn.2 o ho

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
