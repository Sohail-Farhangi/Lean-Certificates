module

public import PCoeff.LoftOpening
public import PCoeff.InkCount

/-! # Ranks at the endpoints of a standard row -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


variable {w h : Fin k} {L R : List (Fin k)}

theorem right_end (hl : L.Nodup) (hf : ∀ i, i ∈ L) (he : L = R ++ [w])
    (x : Fin k → ℝ) :
    position L x w + x w = ∑ i, x i := by
  rw [← spanLen_full hl hf x,he] 
  rw [he] at hl
  have hh : w ∉ R := fun h ↦ hl.disjoint h List.mem_cons_self
  rw [position_at _ _ hh,spanLen_append]
  simp [spanLen]

theorem at_full (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : Run p x f n d a)
    (he : p.top = L ++ [w]) :
    rank (p.iet x) n a (∑ i, x i) = n := by
  obtain ⟨U,h,rfl,rfl⟩ := ha
  have hr := (chart_right hp hx h w).1
  rw [right_end hp.1 (fun i ↦ (hp.2.2 i).1) he x,
    right_end hp.1 (fun i ↦ (hp.2.2 i).1) he (vector U),Prism.Hinge.Ink.total] at hr
  exact hr

theorem at_second (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : Run p x f n d a)
    (hl : p.top = w::L) (hr : p.bottom = R++[w]) :
    rank (p.iet x) n a (x w) = (n:ℝ) - p.jump f w := by
  obtain ⟨U,h,rfl,rfl⟩ := ha
  have hh := (chart_right hp hx h w).1
  have hc := right_end hp.2.1 (fun i ↦ (hp.2.2 i).2) hr (vector U)
  rw [Prism.Hinge.Ink.total] at hc
  simp only [hl,position,↓reduceIte,zero_add] at hh
  rw [hh,Rows.jump,hl,position,ite_eq_left rfl]
  linarith

end Loft
end Relay
end RankBand
end PMix.Fixed
