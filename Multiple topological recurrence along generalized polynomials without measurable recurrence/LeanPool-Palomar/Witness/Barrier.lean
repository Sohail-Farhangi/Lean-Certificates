module
public import Witness.Shadow
/-! Per-column comparison on an old event. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X]

def Bad (T : Dyn X) (f : X → ℂ) (g : ZZ) (z : ℂ) (δ : ℝ) :=
  {p | δ ≤ ‖f (T.act g p) - z * f p‖}

theorem bad_meas (T : Dyn X) {f : X → ℂ} (hf : Measurable f) (g : ZZ) (z : ℂ) (δ : ℝ) :
    MeasurableSet (Bad T f g z δ) :=
  measurableSet_le measurable_const
    (((hf.comp (T.preserves g).measurable).sub (measurable_const.mul hf)).norm)

namespace Tower.Plan
variable {C : Clock X} {B : Plan C} (T : ℕ → Tile)

def barrier (B : Plan C) (j : ℕ) (f : Point X → ℂ) (θ : Bit)
    (t : ℤ) (s : ℕ) (z : ℂ) (δ : ℝ) : Set (Point X) :=
  {p | B.Source j t p ∧ δ ≤ ‖f (B.shadow T θ (t+s) p) - z*f p‖}

variable {j s : ℕ} {f : Point X → ℂ}

theorem barrier_old (hf : B.Reads j f) (θ : Bit) (t : ℤ) (hs : s ≤ 1)
    (z : ℂ) (δ : ℝ) : B.Old j (B.barrier T j f θ t s z δ) := by
  intro x y hx hy he h
  obtain ⟨⟨ha,k,hk,heq⟩,hu⟩ := h
  obtain ⟨hl,he'⟩ := Prod.mk.inj he
  have hb := ha
  rw [hl] at hb
  refine ⟨⟨hb,k,hk,by rwa [← hl]⟩,?_⟩
  have heV : B.view T j x = B.view T j y := by
    simp only [view,hl,he',B.label_from_level T hl]
  have hm := B.shadow_view T (t := t+s) (k := k+s) θ hx ha (by omega) (by omega)
  have hm' := B.shadow_view T (t := t+s) (k := k+s) θ hy hb (by omega) (by omega)
  rw [heV] at hm
  rw [← hf he,← hf (B.sees T le_rfl (hm.trans hm'.symm))]
  exact hu

theorem barrier_subset (hf : B.Reads j f) {θ : Bit} {t : ℤ} {d n : ℕ} (hs : s ≤ 1)
    (he : (n : ℤ) = ((C.P j*d : ℕ) : ℤ)+t)
    {I : Finset ℕ} (hI : ∀ i ∈ I, i+d < C.radix j ∧
      (T j).color (i+d) - (T j).color i = θ ∧ (B.E j).e i = 0 ∧ (B.E j).e (i+d) = s)
    (z : ℂ) (δ : ℝ) {p : Point X} (hp : B.regular p.1)
    (h : p ∈ C.col j I ∩ B.barrier T j f θ t s z δ) :
    p ∈ Bad (B.system T) f (atTime n) z δ := by
  obtain ⟨hi,⟨ha,k,hk,hk'⟩,hu⟩ := h
  obtain ⟨h1,h2,h3,h4⟩ := hI (C.digit j p.1) hi
  have hb : k+s+1 < C.P j := by omega
  have hlong := B.offset T (n := n) hp ha hb h1 rfl (by omega)
  have hshort := B.shadow_view T (t := t+s) θ hp ha hb (by omega)
  rw [h2] at hlong
  have hEq := hf (B.sees T le_rfl (hlong.trans hshort.symm))
  change δ ≤ ‖f (advance (B.system T) n p) - z*f p‖
  rw [hEq]
  exact hu

theorem barrier_mass {ε : ℕ → ℝ} {η : ℝ} (hr : SpaceRoom C T ε η)
    (hf : B.Reads j f) {θ : Bit} {t : ℤ} {d n : ℕ} (hs : s ≤ 1)
    (he : (n : ℤ) = ((C.P j*d : ℕ) : ℤ)+t)
    {I : Finset ℕ} (hl : C.radix j ≤ 128*I.card)
    (hI : ∀ i ∈ I, i+d < C.radix j ∧
      (T j).color (i+d) - (T j).color i = θ ∧ (B.E j).e i = 0 ∧ (B.E j).e (i+d) = s)
    (z : ℂ) (δ : ℝ) :
    C.law.real (B.barrier T j f θ t s z δ) ≤ 128*C.law.real
      (Bad (B.system T) f (atTime n) z δ) := by
  let A := B.barrier T j f θ t s z δ
  have hi : I ⊆ Finset.range (C.radix j) := fun i h => Finset.mem_range.mpr
    (by have := (hI i h).1; omega)
  have hm : C.law.real (C.col j I ∩ A) ≤ C.law.real (Bad (B.system T) f (atTime n) z δ) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [B.ae_live hr] with p hp
    exact barrier_subset T hf hs he hI z δ hp
  rw [(barrier_old T hf θ t hs z δ).mass hr hi] at hm
  have hx : 1/128 ≤ C.weight j I := by
    rw [Clock.weight,le_div_iff₀ (Nat.cast_pos.mpr (C.radix_pos j))]
    linarith [show (C.radix j : ℝ) ≤ 128*I.card by exact_mod_cast hl]
  linarith [mul_le_mul_of_nonneg_right hx (measureReal_nonneg (μ := C.law) (s := A))]
end Tower.Plan
end Witness
