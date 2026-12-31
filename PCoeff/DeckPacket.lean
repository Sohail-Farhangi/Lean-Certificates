module

public import PCoeff.LocalRays
public import PCoeff.CoinMany
public import PCoeff.PlantSlot
public import PCoeff.Witness

/-! # Fixed-length packets with controlled roof and cylinder loss -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

structure Packet (α ι : Type) [Fintype ι] (n : ℕ) where
  pos : 0 < n
  word : ι → Word α n
  inj : Function.Injective word
  law : Dictionary ι

namespace Packet
variable (F : Packet α ι n)

def item (i : ι) : Bundle α := ⟨n,F.pos,F.word i⟩

def Cheap (G : Gauge α) (C : ℝ) :=
  ∀ i, F.law.free i ≤ exp C * G.wt G.b (F.word i) ∧
    G.roof n (F.word i) ≤ C*n

theorem Cheap.mono {F : Packet α ι n} (h : F.Cheap G C) (hr : C ≤ R) :
    F.Cheap G R := fun i ↦
  ⟨(h i).1.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hr) (G.wt_pos _ _).le),
    (h i).2.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))⟩

def small (a : ι) (f : ι → α) (hf : Function.Injective f) : Packet α ι 1 where
  pos := one_pos
  word i _ := f i
  inj := fun _ _ h ↦ hf (congrFun h 0)
  law := by
    have : Nonempty ι := ⟨a⟩
    have hh : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹,fun _ ↦ inv_pos.mpr hh,by simp [hh.ne'],a⟩

end Packet

end Deck

end PMix.Fixed
