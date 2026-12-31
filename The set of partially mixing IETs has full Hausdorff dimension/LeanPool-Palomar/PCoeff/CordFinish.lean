module

public import PCoeff.CordBalance

/-! # A single contiguous stretch forces equality of heights -/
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

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}


theorem Path.different (hd : Path (After A) j (j::D) m) : j ≠ m := by
  rintro rfl
  have ha := hd.distance (fun _ ↦ (1:ℝ))
  have hb : 0 < spanLen (j::D) (fun _ ↦ (1:ℝ)) := by
    exact add_pos_of_pos_of_nonneg one_pos (spanLen_nonneg D (fun _ ↦ one_pos))
  linarith

theorem finish (hs : Solitary p) (L : End p w B C)
    (hU : ((j::D)++U).Perm C)
    (hd : Path (After p.bottom) j (j::D) m)
    (hu : Path (After p.top) m U j) : False := by
  have hj : j ∈ C := hU.mem_iff.mp List.mem_cons_self
  obtain ⟨A,E,rfl⟩ := block L.valid L.bottom hj hd
  obtain ⟨X,hX⟩ := L.top
  have hr := turnT (C:=A++(j::D)) (D:=m::E) L.valid hX L.bottom
  let q : Rows (Fin k) := ⟨X++[w],B++w::((m::E)++(A++(j::D)))⟩
  have hq : q.Valid := hr.valid L.valid
  apply hd.different
  apply hs q hr
  intro z
  have ht := hu.distance z
  rw [hX,balance hU] at ht
  have hm : position q.bottom z m = spanLen (B++[w]) z := by
    have he : q.bottom = (B++[w])++m::(E++(A++j::D)) := by simp [q]
    rw [he,suffix_position (by rw [← he]; exact hq.2.1)]
  have hj' : position q.bottom z j = spanLen ((B++[w])++((m::E)++A)) z := by
    have he : q.bottom = (B++[w])++((m::E)++A)++j::D := by simp [q]
    rw [he,suffix_position (by rw [← he]; exact hq.2.1)]
  rw [spanLen_append] at hj'
  rw [height_eq,height_eq,Suspend.up,Suspend.up,dn,dn,hm,hj']
  change position (X++[w]) z j + _ = position (X++[w]) z m + _
  linarith only [ht]

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
