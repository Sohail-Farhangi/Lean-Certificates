module

public import PMix.ZipThrough
public import PMix.ZipLong

/-! # Transporting both times by the return map -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

namespace Return
variable (C : B.Rows) (D : T.Rows)

def unwrap (c : ℝ) := draw D (represent C.put c)

variable (F : Return B T c)
include F

include D in
theorem model : ∃ d, Model T (scaled C.H c) (represent C.put c) d := by
  have he : (0:ℝ) < e := B.epos
  have hf : (0:ℝ) < f := T.epos
  let d := min (f:ℝ) ((e:ℝ)/c)
  have hd : d ≤ f := min_le_left _ _
  have hs : c*d ≤ e := by
    rw [mul_comm]
    exact (le_div_iff₀ F.pos).mp (min_le_right _ _)
  exact ⟨d,(F.recoded C hd hs).model D (lt_min hf (div_pos he F.pos)) hd⟩

theorem horizontal (s : ℝ) (p : D.Points) :
    unwrap C D c (D.H.move s p) = C.H.move (c*s) (unwrap C D c p) := by
  obtain ⟨d,h⟩ := F.model C D
  exact long_steps (H := D.H) (G := scaled C.H c) (f := unwrap C D c)
    h.pos (fun z _ hu ↦ h.short D z hu) s p

theorem on_put {x : ℝ} (hx : x ∈ Ico 0 T.W) (y : ℝ) :
    unwrap C D c (D.put x y) = C.put (c*x) (c⁻¹*y) := by
  obtain ⟨d,h⟩ := F.model C D
  exact h.over.draw_put D hx y

theorem vertical (t : ℝ) (p : D.Points) :
    unwrap C D c (D.V.move t p) = C.V.move (c⁻¹*t) (unwrap C D c p) := by
  obtain ⟨i,x,y,hx,_,hp⟩ := D.chart.full p
  change p = D.put (T.L i + x) y at hp
  rw [hp,D.up,F.on_put C D (T.inside hx),F.on_put C D (T.inside hx),C.up,mul_add c⁻¹]

end Return
end PMix.Zip
