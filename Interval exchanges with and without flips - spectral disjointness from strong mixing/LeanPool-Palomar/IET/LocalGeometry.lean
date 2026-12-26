module

public import IET.LocalClock
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Building the analytic chart data from the geometric base

For the real-line model the change-of-variables requirement on the
normalized base is automatic. The remaining levels only have to be
iterates of the base modulo zero. A return equation on the base itself
then gives the return equation simultaneously on every partial level.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set
open scoped Topology ENNReal Function

/-- The chart map of width a and left endpoint b. -/
def affine (a b : ℝ) (y : ℝ) := b + a * y

theorem affine_measurable {a : ℝ} (ha : 0 < a) (b : ℝ) :
    MeasurableEmbedding (affine a b) :=
  ((Homeomorph.mulLeft₀ a ha.ne').trans (Homeomorph.addLeft b)).toMeasurableEquiv.measurableEmbedding

theorem affine_scale {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ENNReal.ofReal a • volume.map (affine a b) = volume := by
  have h : ENNReal.ofReal a • volume.map (a * ·) = volume := by
    simpa only [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne'
  change ENNReal.ofReal a • volume.map ((b + ·) ∘ (a * ·)) = volume
  have hb : Measurable (b + ·) := by fun_prop
  rw [← Measure.map_map hb (by fun_prop), ← Measure.map_smul _ hb.aemeasurable,
    h, map_add_left_eq_self]

/-- Change of variables for affine charts in restricted Lebesgue measure. -/
theorem Piece.affine {a b : ℝ} (ha : 0 < a) {D A J : Set ℝ} (hd : MeasurableSet D)
    (hD : D ⊆ A) (hj : MapsTo (Local.affine a b) D J) :
    Piece (volume.restrict J) (volume.restrict A) a D (Local.affine a b)
      (Local.affine a b '' D) := by
  have hm := affine_measurable ha b
  have he := hm.measurableSet_image.mpr hd
  refine ⟨ha, hd, he, hm.measurable, ?_⟩
  rw [Measure.restrict_restrict_of_subset hD,
    Measure.restrict_restrict_of_subset hj.image_subset]
  have h := congrArg (fun m : Measure ℝ => m.restrict (Local.affine a b '' D))
    (affine_scale ha b)
  rw [Measure.restrict_smul, Measure.restrict_map hm.measurable he,
    Set.preimage_image_eq _ hm.injective] at h
  exact h

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ω : Measure Y}
  {T : X → X} {a : ℝ} {D I : Set Y} {E : Set X} {x : Y → X}

theorem Piece.move (p : Piece μ ω a D x E) (hT : MeasurePreserving T μ μ)
    {E' : Set X} (hm : MeasurableSet E') (he : T ⁻¹' E' =ᵐ[μ] E) :
    Piece μ ω a D (T ∘ x) E' := by
  refine ⟨p.pos, p.src, hm, hT.measurable.comp p.meas, ?_⟩
  rw [← Measure.map_map hT.measurable p.meas, ← Measure.map_smul _ hT.measurable.aemeasurable,
    p.scale, ← Measure.restrict_congr_set he, ← Measure.restrict_map hT.measurable hm, hT.map_eq]

namespace Tower

/-- Produce a partial tower from a single base chart and its levels.
The domain need not be an interval: it may be the union of all good branches. -/
def ofBase (p : Piece μ ω a D x E) (hT : MeasurePreserving T μ μ)
    {q : ℕ} (B : Fin q → Set X) (hm : ∀ l, MeasurableSet (B l))
    (he : ∀ l : Fin q, T^[l.val] ⁻¹' B l =ᵐ[μ] E) (hd : Pairwise (Disjoint on B)) :
    Tower μ ω where
  q := q
  a := a
  pos := p.pos
  good := D
  level := B
  view l := T^[l.val] ∘ x
  piece l := p.move (hT.iterate l.val) (hm l) (he l)
  disjoint := hd

variable {q : ℕ} {B : Fin q → Set X} {p : Piece μ ω a D x E}
  {hT : MeasurePreserving T μ μ} {hm : ∀ l, MeasurableSet (B l)}
  {he : ∀ l : Fin q, T^[l.val] ⁻¹' B l =ᵐ[μ] E} {hd : Pairwise (Disjoint on B)}

theorem ofBase_advances : (ofBase p hT B hm he hd).Advances T := by
  intro i j hij
  apply Eventually.of_forall
  intro y
  change T (T^[i.val] (x y)) = T^[j.val] (x y)
  rw [← hij, Function.iterate_succ_apply']

/-- Build the reference levels over any smaller base. -/
def reference {E' : Set X} (r : Piece μ ω a I x E') (hi : I ⊆ D)
    (C : Fin q → Set X) (hc : ∀ l, MeasurableSet (C l))
    (hC : ∀ l : Fin q, T^[l.val] ⁻¹' C l =ᵐ[μ] E') (hdis : Pairwise (Disjoint on C)) :
    Reference (ofBase p hT B hm he hd) where
  base := I
  meas := r.src
  sub := hi
  part := C
  piece l := r.move (hT.iterate l.val) (hc l) (hC l)
  disjoint := hdis

/-- The entire clock relation follows from first return on the base;
no extra relations on higher levels have to be checked. -/
theorem ofBase_returns {S : Y → Y} {A : Set Y} {k : ℕ}
    (hr : ∀ᵐ y ∂ω, y ∈ A → y ∈ D ∧ S y ∈ D ∧ T^[k] (x y) = x (S y)) :
    (ofBase p hT B hm he hd).Returns T S A k := by
  refine ⟨k, rfl, ?_⟩
  filter_upwards [hr] with y hy h
  obtain ⟨h₁,h₂,h₃⟩ := hy h
  refine ⟨h₁,h₂,?_⟩
  intro l
  change T^[k] (T^[l.val] (x y)) = T^[l.val] (x (S y))
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h₃]

end Tower

end IET.Local

end
