module

public import PCoeff.GateScreen
public import PCoeff.GateReach

/-! # Pathwise sign control at every sufficiently long prescribed entry -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable [Fintype ι] {P : Dictionary ι} {L : ℕ} {γ : ℝ}


variable {F : ℕ → ℕ → Square k} {N : ℕ → ℕ → ℕ} {ω : ℕ → ι}

def passes (A : ι → Square k) (B c : ℝ) (L : ℕ) (ω : ℕ → ι)
    (m e : ℕ) (F : ℕ → Square k) (l : ℕ) :=
  ∀ v ∈ normals F B c m l (chain F l), v ≠ 0 →
    Signed (multiply A (segment ω (e-m/L) (m/L)) *ᵥ v)

omit [Fintype ι] in
theorem safe (h : Avoids (warned A B c L F N) ω) :
    ∀ᶠ m : ℕ in atTop, ∀ e ≥ m, passes A B c L ω m e (F e) (N e m) := by
  filter_upwards [h] with m hm e he v hv hn
  have ha := hm (e-m)
  have hd := Nat.div_le_self m L
  have ht : (segment ω (e-m) m).drop (m-m/L) = segment ω (e-m/L) (m/L) := by
    have hh := segment_add ω (e-m) (m-m/L) (m/L)
    rw [Nat.sub_add_cancel hd,show e-m+(m-m/L) = e-m/L by omega] at hh
    rw [hh]
    simpa only [seg_len] using List.drop_left (l₁:=segment ω (e-m) (m-m/L)) (l₂:=segment ω (e-m/L) (m/L))
  simp only [warned,length_word,Nat.sub_add_cancel he,ht] at ha
  exact Classical.byContradiction fun hs ↦ ha ⟨v,hv,hn,hs⟩

end PMix.Window.Gate
