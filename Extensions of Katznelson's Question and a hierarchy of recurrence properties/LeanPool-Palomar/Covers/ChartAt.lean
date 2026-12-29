module
public import Covers.Dilation

/-! Scale the whole finite diagram, including its common label, by a fixed H. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

variable {D : ℕ → Archive} {L : ℕ → ℕ} {p : Profile} {m : ℕ}
    {η : ℕ → ℝ≥0∞} {ε : ℕ → ℕ → ℝ≥0∞}

def Diagram.expand (d : Diagram D L η p m) (H : ℕ) :
    Diagram (spread H D) (gaps H L) η p m where
  A := d.A
  B := d.B
  high := d.high
  aux := d.aux
  label := fun x y => (H : ℤ) * d.label x y
  size := d.size
  thin := d.thin
  realize := by
    intro u x y i a b ha hb
    obtain ⟨r,hr,hf,hp,he⟩ := d.realize u x y i a b ha hb
    refine ⟨timesH H r,mem_image_of_mem _ hr,hf,hp,?_⟩
    simp only [timesH,he,mul_add,mul_sub,gaps,Nat.cast_mul]

/-- The extra, possibly nonsummable, bound η can always be taken to be one.
Only the separate row estimates are used in the cost argument. -/
def ChartsAt (D : ℕ → Archive) (L : ℕ → ℕ) (ε : ℕ → ℕ → ℝ≥0∞) (p : Profile) :=
  ∀ m, 0 < m → ∃ (η : ℕ → ℝ≥0∞) (d : Diagram D L η p m),
    ∀ u i, Thin (d.aux u i) (ε u i.val)

theorem ChartsAt.expand (h : ChartsAt D L ε p) (H : ℕ) :
    ChartsAt (spread H D) (gaps H L) ε p := by
  intro m hm
  obtain ⟨η,d,hd⟩ := h m hm
  exact ⟨η,d.expand H,hd⟩

end Katznelson.Eleven
end
