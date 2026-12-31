module

public import PCoeff.GlowNext
public import PCoeff.GlowMany

/-! # Four full drops contradict the row costs -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


def Bound (p : Rows (Fin k)) (x z : Space k) (d b : ℝ) :=
  ∀ q l, Walk p l q → ∀ y, Widths l x y → RowCosts q y (undo l z) d b

theorem Bound.later (hh : Bound p x z d b) (h : Walk p l q) (hw : Widths l x y) :
    Bound q y (undo l z) d b := by
  intro r M h' Y hw'
  rw [← undo_append h h']
  exact hh _ _ (h.append h') _ (Bay.Cliff.widen h hw h' hw')

def four (K b : ℝ) := both K (both K b)

theorem barred (hk : 3 ≤ k) (h : Walk p l q) (hc : Cushion p l x R K)
    (hp : p.Valid) (hz : z ∈ cone p) (hw : Widths l x X)
    (hK : 1 ≤ K) (hd : 0 ≤ d) (hb : d ≤ b) (hB : four K b ≤ R)
    (hx : ∀ j, four K b < x j) (hi : X i ≤ b)
    (hs : 2*a < height p z j*d) (ht : Bound p x z d a) : False := by
  obtain ⟨o,ho,_⟩ := outsider hk j j
  have h₁ := both_le hK (hd.trans hb)
  have h₂ := both_le hK ((hd.trans hb).trans h₁)
  have h₃ : ∀ m ∈ ({j} : Set (Fin k)), 2*a < height p z m*d := by simpa using hs
  obtain ⟨M,N,r,y,m,_,hM,wM,hN,wN,cN,hy,hm,ht'⟩ := hc.next h hp hz hw hK
    ((hd.trans hb).trans h₁) hB hx (hi.trans h₁) (U₀:={j}) (n₀:=o) (j:=j) ho rfl hd h₃
  have hv := undo_cone hM hp hz
  have hj' := hs.trans_le (mul_le_mul_of_nonneg_right (height_mono hM hp hz j) hd)
  obtain ⟨n,hn,hn'⟩ := outsider hk j m
  have h₄ : ∀ t ∈ ({j,m} : Set (Fin k)), 2*a < height r (undo M z) t*d := by
    rintro t (rfl|ht'')
    · exact hj'
    rw [show t = m from ht'']
    exact ht'
  obtain ⟨L,V,s,Y,t,_,hL,wL,_,_,_,hY,hnm,h₅⟩ := cN.next hN (hM.valid hp) hv wN hK
    (hd.trans hb) (h₂.trans hB) hy hi (U₀:={j,m}) (n₀:=n) (j:=j) (by simp [hn,hn']) (by simp) hd h₄
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hnm
  have h₆ := height_mono hL (hM.valid hp) hv
  exact too_many (ht.later hM wM _ _ hL _ wL) (undo_cone hL (hM.valid hp) hv)
    hd (fun i ↦ hb.trans (hY i).le)
    (hj'.trans_le (mul_le_mul_of_nonneg_right (h₆ _) hd))
    (ht'.trans_le (mul_le_mul_of_nonneg_right (h₆ _) hd)) h₅
    (Ne.symm (show m ≠ j from hm)) hnm.1 hnm.2

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
