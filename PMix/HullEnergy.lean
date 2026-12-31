module

public import PMix.HullBlend

/-! # The infimum of mean-square norms of twisted averages -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}

def energy (m : Measure X) (f : X → ℂ) := ∫ x, ‖f x‖^2 ∂m
def floor (m : Measure X) (S : I → X → X) (W : I → X → ℂ) (u : X → ℂ) :=
  sInf (energy m '' {f | Blend S W u f})

theorem above (h : Blend S W u f) : floor m S W u ≤ energy m f := by
  have hb : BddBelow (energy m '' {g | Blend S W u g}) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact integral_nonneg fun x ↦ sq_nonneg _
  exact csInf_le hb ⟨f,h,rfl⟩

structure Near (m : Measure X) (S : I → X → X) (W : I → X → ℂ) (u : X → ℂ) (n : ℕ) (f : X → ℂ) : Prop where
  avg : Blend S W u f
  low : energy m f ≤ floor m S W u + (toll n)^2

theorem approx (m : Measure X) (S : I → X → X) (W : I → X → ℂ) (u : X → ℂ) (n : ℕ) :
    ∃ f, Near m S W u n f := by
  have hn : (energy m '' {g | Blend S W u g}).Nonempty := ⟨_,_,Blend.seed,rfl⟩
  have hh := lt_add_of_pos_right (floor m S W u) (sq_pos_of_pos (toll_pos n))
  obtain ⟨_,⟨g,hg,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn hh
  exact ⟨g,hg,h.le⟩


end Hull
end PMix.Twist
