module

public import PCoeff.LineageStripLaw
public import PCoeff.LineageTests
public import PMix.StripShade
public import PMix.StripTint
public import PMix.StripApproach
public import PMix.StripMasks

/-! # Continuous displacement weights and approximation by tower tests -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


def clearance (α β H : ℝ) (d : Plane) : ℝ :=
  min ‖d‖ (min (α+d.2) (H-(β+d.2)))

def shade (N : ℕ) (α β H : ℝ) (d : Plane) : ℝ :=
  min 1 ((N:ℝ) * max 0 (clearance α β H d))

theorem shade_cont (N : ℕ) :
    Continuous (fun y : ℝ × ℝ × ℝ × Plane ↦ shade N y.1 y.2.1 y.2.2.1 y.2.2.2) := by
  unfold shade clearance
  fun_prop

theorem shade_le (N : ℕ) (α β H : ℝ) (d : Plane) :
    |shade N α β H d| ≤ 1 := by
  unfold shade
  rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)))]
  exact min_le_left _ _

theorem shade_safe {d : Plane} (h : shade N α β H d ≠ 0) :
    0 < ‖d‖ ∧ 0 < α+d.2 ∧ β+d.2 < H := by
  have h₀ : 0 < clearance α β H d := by
    by_contra! he
    exact h (by simp [shade,max_eq_left he])
  rw [clearance,lt_min_iff,lt_min_iff,sub_pos] at h₀
  exact h₀

theorem shade_diag (N : ℕ) (α β H : ℝ) : shade N α β H 0 = 0 := by
  by_contra hn
  simpa only [norm_zero,lt_self_iff_false] using (shade_safe hn).1

theorem mdisplacement : Measurable displacement := measurable_snd.sub measurable_fst

theorem shade_m (N : ℕ) (α β H : ℝ) :
    Measurable (fun z ↦ shade N α β H (displacement z)) :=
  (shade_cont N).measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk mdisplacement)))

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


def tinted (U : Atlas n) (w : Row (n+2)) (I K : Fin (n+2)) (Y : Plane → ℝ)
    (N : ℕ) (α β H : ℝ) (p : Graph) :=
  if p.1.1 ∈ piece U.ch.row.top w I ∧ p.2.1 ∈ piece U.ch.row.top w K ∧
    Y p.1 ∈ Ico α β then shade N α β H (displacement p) else 0

def sampleY (S : ℝ) (p : Plane) := (rankAt S p : ℝ)/S

def tintNow (U : Atlas n) (ω : ℕ → Fin U.m) (I K : Fin (n+2)) (N : ℕ)
    (α β : ℝ) (j : ℕ) :=
  tinted U (U.wAt ω j) I K (sampleY (U.scaleAt ω j)) N α β (U.rAt ω j K)

def tintLimit (u : U.states ω) (I K : Fin (n+2)) (N : ℕ) (α β : ℝ) :=
  tinted U u.val.1.1 I K Prod.snd N α β (u.val.1.2 K)

theorem msampleY (S : ℝ) : Measurable (sampleY S) :=
  ((measurable_of_countable (fun r : ℕ ↦ (r:ℝ))).comp (mrank S)).div_const _

theorem tinted_mask (U : Atlas n) {Y : Plane → ℝ} (hy : Measurable Y) (w : Row (n+2))
    (I K : Fin (n+2)) (N : ℕ) (α β H : ℝ) : Mask (tinted U w I K Y N α β H) where
  meas := Measurable.ite ((measurableSet_Ico.preimage measurable_fst.fst).inter
    ((measurableSet_Ico.preimage measurable_snd.fst).inter
      (measurableSet_Ico.preimage (hy.comp measurable_fst)))) (shade_m _ _ _ _) measurable_const
  bound p := by
    unfold tinted
    split
    · exact shade_le _ _ _ _ _
    simp

theorem tinted_diag (U : Atlas n) (w : Row (n+2)) (I K : Fin (n+2)) (Y : Plane → ℝ) (N : ℕ)
    (α β H : ℝ) {p : Graph} (hp : p.1 = p.2) : tinted U w I K Y N α β H p = 0 := by
  simp only [tinted,displacement,hp,sub_self,shade_diag,ite_self]

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


theorem tint_sequence {z : ℕ → Graph} (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 q))
    (hx : q.1.1 ∉ (A.Frame u).field) (hy : q.2.1 ∉ (A.Frame u).field)
    (hp : 0 < q.1.2) (ha : q.1.2 ≠ α) (hc : q.1.2 ≠ β) :
    Tendsto (fun j ↦ tintNow U ω I K N α β (b j) (z j)) atTop
      (𝓝 (tintLimit u I K N α β q)) := by
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.Frame u).w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (fun j ↦ U.rAt ω (b j) K) atTop (𝓝 (u.val.1.2 K)) :=
    tendsto_pi_nhds.mp hb.fst_nhds.snd_nhds K
  have ht : Tendsto (fun j ↦ sampleY (U.scaleAt ω (b j)) (z j).1)
      atTop (𝓝 q.1.2) := by
    simp only [sampleY,rankAt,div_eq_inv_mul]
    exact lower_tendsto (A.scale_top.comp hbig) hz.fst_nhds.snd_nhds hp
  have hd : Tendsto (fun j ↦ displacement (z j)) atTop (𝓝 (displacement q)) :=
    hz.snd_nhds.sub hz.fst_nhds
  have hs : Tendsto (fun j ↦ shade N α β (U.rAt ω (b j) K) (displacement (z j)))
      atTop (𝓝 (shade N α β (u.val.1.2 K) (displacement q))) :=
    (shade_cont N).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hr.prodMk_nhds hd)))
  have hf := fixed_piece (A.Frame u) hw hz.fst_nhds.fst_nhds hx I
  have hg := fixed_piece (A.Frame u) hw hz.snd_nhds.fst_nhds hy K
  have hl := fixed_Ico tendsto_const_nhds tendsto_const_nhds ht ha hc
  unfold tintLimit tinted
  split
  · rename_i h
    refine hs.congr' ?_
    filter_upwards [hf,hg,hl] with j hj hk hm
    exact (ite_eq_left (show _ ∧ _ ∧ _ from
      ⟨hj.mpr h.1,hk.mpr h.2.1,hm.mpr h.2.2⟩)).symm
  rename_i h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf,hg,hl] with j hj hk hm
  unfold tintNow tinted
  exact (ite_eq_right (fun he ↦ h ⟨hj.mp he.1,hk.mp he.2.1,hm.mp he.2.2⟩)).symm

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Lineage.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


theorem no_height (a : ℝ) : ∀ᵐ p : Plane, p.2 ≠ a := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne a)

theorem inside_chart (u : U.states ω) :
    ∀ᵐ p ∂volume.restrict (domain U.ch.row u.val.1.1 u.val.1.2),
      p ∈ domain U.ch.row u.val.1.1 u.val.1.2 ∧ 0 < p.2 ∧ p.1 ∉ (A.Frame u).field := by
  filter_upwards [ae_restrict_mem (domain_meas U.ch.row _ _),ae_restrict_of_ae (no_height 0),
    ae_restrict_of_ae (generic_plane (A.Frame u).field 0)] with p hp he hh
  refine ⟨hp,?_,hh.1⟩
  obtain ⟨_,_,hy⟩ := hp
  exact hy.1.lt_of_ne he.symm

include A in
theorem tint_masks (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hj : Both u J)
    (I K : Fin (n+2)) (N : ℕ) (α β : ℝ) :
    Masks J b (tintNow U ω I K N α β) (tintLimit u I K N α β) := by
  refine ⟨fun _ ↦ tinted_mask U (msampleY _) _ _ _ _ _ _ _,
    tinted_mask U measurable_snd _ _ _ _ _ _ _,fun _ hp ↦ tinted_diag U _ _ _ _ _ _ _ _ hp,?_⟩
  have hf := hj.fst.quasiMeasurePreserving
  filter_upwards [hf.ae (A.inside_chart u),hj.snd.quasiMeasurePreserving.ae (A.inside_chart u),
    hf.ae (ae_restrict_of_ae (no_height α)),hf.ae (ae_restrict_of_ae (no_height β))]
    with q hq hq' ha hc
  apply Weak.by_seq
  intro a hh z hz
  exact A.tint_sequence (b := b ∘ a) (hbig.comp hh) (hb.comp hh) hz hq.2.2 hq'.2.2 hq.2.1 ha hc

end Admitted
end PMix.Lineage.Atlas
end
