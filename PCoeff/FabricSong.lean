module

public import PCoeff.FabricPotential
public import PCoeff.FabricBands
public import PMix.CountFirst
public import PMix.PhaseTally
public import PMix.PhaseVoice

/-! # Characters factoring through the real return-time group -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


def tallyAt (t : ℝ) (p : C.Points) := Twist.first C.r (C.ht p + t - C.ht (C.V.move t p))

theorem tally_spec (t : ℝ) (p : C.Points) :
    coord C.r (C.tallyAt t p) = C.ht p + t - C.ht (C.V.move t p) := by
  obtain ⟨v,hv,_⟩ := C.common_period p t
  exact first_spec ⟨-v,by rw [map_neg,← hv,neg_sub]; rfl⟩

structure Sings (z : Book (n+1)) : Prop extends Tuned z where
  respects : ∀ a b, coord C.r a = coord C.r b → z a = z b

theorem tally_zero (hz : C.Sings z) (p : C.Points) : z (C.tallyAt 0 p) = 1 := by
  rw [← hz.toTuned.zero]
  apply hz.respects
  rw [C.tally_spec,C.V.zero,add_zero,sub_self,map_zero]

theorem tally_add (hz : C.Sings z) (s t : ℝ) (p : C.Points) :
    z (C.tallyAt (s+t) p) = z (C.tallyAt s p) * z (C.tallyAt t (C.V.move s p)) := by
  rw [← hz.add]
  apply hz.respects
  rw [map_add,C.tally_spec,C.tally_spec,C.tally_spec,C.V.add]
  ring

theorem mtally (t : ℝ) : Measurable (C.tallyAt t) :=
  (mfirst C.r).comp
    ((C.mht.add measurable_const).sub (C.mht.comp (C.vertical_meas t)))

theorem tally_flat (hz : C.Sings z) (p : C.Points) (h : C.ht p+t ∈ Ico 0 (C.r (C.label p))) :
    z (C.tallyAt t p) = 1 := by
  rw [← hz.toTuned.zero]
  apply hz.respects
  rw [C.tally_spec,(C.rise p t h).2,sub_self,map_zero]

end PMix.Fixed.Fabric.Sheet
end

section
namespace PMix.Fixed.Fabric.Sheet
open PMix.Sectors PMix.Rauzy
open Set MeasureTheory Filter
open scoped Topology
variable {n : ℕ} (C : Sheet (n+1)) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


def voice (z : Book (n+1)) (t : ℝ) (p : C.Points) := z (C.tallyAt t p)

theorem mvoice (z : Book (n+1)) (t : ℝ) : Measurable (C.voice z t) :=
  (measurable_of_countable z).comp (C.mtally t)

theorem voiced (hz : C.Sings z) : Cocycle C.V (C.voice z) where
  unit _ := ⟨C.mvoice _ _, fun _ ↦ hz.unit _⟩
  zero p := C.tally_zero hz p
  add s t p := C.tally_add hz s t p

theorem voice_near (t : ℝ) (p : C.Points) :
    ∀ᶠ s in 𝓝[≥] t, C.tallyAt s p = C.tallyAt t p := by
  let q := C.V.move t p
  have hh := (C.ht_in q).2
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show t < C.r (C.label q) - C.ht q + t by linarith))] with s hs h'
  have he : C.ht q + (s-t) ∈ Ico 0 (C.r (C.label q)) :=
    ⟨add_nonneg (C.ht_in q).1 (sub_nonneg.mpr hs),by linarith⟩
  have h := (C.rise q (s-t) he).2
  dsimp [q] at h
  rw [← C.V.add,show t+(s-t) = s by ring] at h
  unfold tallyAt
  rw [h,show C.ht p+s-(C.ht (C.V.move t p)+(s-t)) = C.ht p+t-C.ht (C.V.move t p) by ring]

end PMix.Fixed.Fabric.Sheet
end
