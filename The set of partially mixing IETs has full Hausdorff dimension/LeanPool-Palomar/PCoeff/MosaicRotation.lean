module

public import PCoeff.MosaicSweepLedger
public import PCoeff.MosaicWhirlLedger

/-! # Exposing a chosen bottom winner by cyclic top rotations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


def Promote (p : Rows (Fin k)) (w i : Fin k) (L : List (Fin k))
    (l : List (Arrow (Fin k))) :=
  ∃ q u b r, Whirl p q w u ∧ Sweep q w i L b ∧ Whirl q p w r ∧ l = u++b++r

theorem rotation (h : Rail p w) (ht : p.top = A++[w]) (hb : p.bottom = w::(B++i::V)) :
    let q : Rows (Fin k) := ⟨A++[w],w::((V++B)++[i])⟩
    ∃ u r, Whirl p q w u ∧ Whirl q p w r := by
  intro q
  obtain ⟨h₁,h₂,h₃,h₄⟩ := expose h.ok ht hb
  have hq : Rail q w :=
    ⟨h₁.valid h.ok,⟨A,rfl⟩,⟨_,rfl⟩⟩
  have hn := h.ok.2.1
  rw [hb] at hn
  have hL := (List.nodup_cons.mp hn).2
  have hV := (List.nodup_cons.mp (List.nodup_append'.mp hL).2.1).2
  have hB : (B++[i]).Nodup := by
    exact (List.nodup_append'.mp (show ((B++[i])++V).Nodup from
      by simpa using hL)).1
  exact ⟨_,_,⟨h,hq,ht,h₁,_,List.nodup_reverse.mpr hV,h₃,rfl⟩,
    ⟨hq,h,ht.symm,h₂,_,List.nodup_reverse.mpr hB,h₄,rfl⟩⟩

end Mosaic

end PMix.Fixed
