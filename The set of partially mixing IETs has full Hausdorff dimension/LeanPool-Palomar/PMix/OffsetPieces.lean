module

public import PMix.OffsetWindows

/-! # Integrating the occurrence-by-occurrence horizontal estimate

Pool all retained occurrences of each label into a submeasure on the
original cell. Their vertical pushforward counts all multiplicities.
The horizontal comparison need only hold almost everywhere for this
submeasure.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace PMix.Offset

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  {h B q A D : ℝ} {f : ℝ → ℝ} {z d : X → ℝ}

omit [IsFiniteMeasure ν] in
theorem push_volume (hz : Measurable z) (ha : 0 ≤ A)
    (hmap : ν.map z = ENNReal.ofReal A • volume.restrict (window h B)) (hb : |B| ≤ h) :
    ν.real univ ≤ A * h := by
  have hm : ν univ = (ν.map z) univ := by rw [Measure.map_apply hz MeasurableSet.univ,preimage_univ]
  rw [measureReal_def,hm,hmap,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ← measureReal_def,window_length hb]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg B)) ha

theorem push_bound (hz : Measurable z) (ha : 0 ≤ A)
    (hmap : ν.map z = ENNReal.ofReal A • volume.restrict (window h B)) (hb : |B| ≤ h)
    (hf : Measurable f) (hd : Integrable d ν) (hbd : ∀ x, f x ∈ Icc 0 D)
    (hq : 0 ≤ q) (hc : ∀ᵐ x ∂ν, f (z x) ≤ d x + q) :
    A * ((∫ y in window h B, f y) - q * h) ≤ ∫ x, d x ∂ν := by
  have hi : Integrable (fun x ↦ f (z x)) ν := by
    refine Integrable.of_bound (hf.comp hz).aestronglyMeasurable D (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hbd _).1]
    exact (hbd _).2
  have hcmp := integral_mono_ae hi (hd.add (integrable_const q)) hc
  have he : (∫ x, f (z x) ∂ν) = A * ∫ y in window h B, f y := by
    rw [← integral_map hz.aemeasurable hf.aestronglyMeasurable, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal ha, smul_eq_mul]
  change (∫ x, f (z x) ∂ν) ≤ ∫ x, d x + q ∂ν at hcmp
  rw [he,integral_add hd (integrable_const q),integral_const,smul_eq_mul] at hcmp
  have herr := mul_le_mul_of_nonneg_right (push_volume hz ha hmap hb) hq
  linarith only [hcmp,herr]

variable {P : Constants} {S r w : ℝ} {m : Measure X} {F : Set X}

structure Pieces (C : Column P S r) (B w : ℝ) (m : Measure X) (F : Set X) where
  part : Fin P.d → Measure X
  cover : ∑ i, part i ≤ m.restrict F
  coord : Fin P.d → X → ℝ
  measurable : ∀ i, Measurable (coord i)
  uniform : ∀ i, (part i).map (coord i) =
    ENNReal.ofReal (w * (C.N i / S)) • volume.restrict (window (C.height i) B)

namespace Pieces
variable {C : Column P S r} (G : Pieces C B w m F)

theorem le (i : Fin P.d) : G.part i ≤ m.restrict F :=
  (Finset.single_le_sum (s := Finset.univ) (f := G.part)
    (fun j _ ↦ Measure.zero_le (G.part j)) (Finset.mem_univ i)).trans G.cover

theorem integral [IsFiniteMeasure m] (hs : 0 < S) (hw : 0 ≤ w) (hb : |B| ≤ P.ε)
    (hd : IntegrableOn d F m) (hn : ∀ x, 0 ≤ d x)
    {g : Fin P.d → ℝ → ℝ} (hg : ∀ i, Measurable (g i))
    (hbd : ∀ i z, g i z ∈ Icc 0 P.D) (hq : 0 ≤ q)
    (hc : ∀ i, ∀ᵐ x ∂G.part i, g i (G.coord i x) ≤ d x + q) :
    w * (∑ i, (C.N i / S) * ((∫ y in window (C.height i) B, g i y) - q * C.height i)) ≤
      ∫ x in F, d x ∂m := by
  have hi := fun i ↦ (show Integrable d (m.restrict F) from hd).mono_measure (G.le i)
  have hl := integral_mono_measure G.cover (.of_forall hn)
    (show Integrable d (m.restrict F) from hd)
  rw [integral_finsetSum_measure (fun i _ ↦ hi i)] at hl
  apply le_trans _ hl
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := isFiniteMeasure_of_le (m.restrict F) (G.le i)
  have hB : |B| ≤ C.height i := hb.trans ((P.eps_height.le.trans
    (half_le_self P.low.le)).trans (C.height_low i))
  rw [← mul_assoc]
  exact push_bound (G.measurable i) (mul_nonneg hw (div_nonneg (C.nonneg i) hs.le))
    (G.uniform i) hB (hg i) (hi i) (hbd i) hq (hc i)

end Pieces
end PMix.Offset
