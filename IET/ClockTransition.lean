module

public import IET.ClockRational
public import IET.ClockGerm

/-!
# The actual monomial substitution for a clock arrow

Two frames may have different adapted bases. On the integer exponents
the map goes from target to source, and on phases in the reverse direction.
The equality of restricted good filters follows from preservation of the
phase law and almost-everywhere invariance of the good event.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory IET.Boundary IET.QuotientLine IET.Slide

variable {Δ Γ G H : Type*} [AddCommGroup Δ] [AddCommGroup Γ] [AddCommGroup G] [AddCommGroup H]
  [MeasurableSpace Circle] [BorelSpace Circle]

def pullEquiv (D : Γ ≃+ Δ) : Phase Δ ≃ᵐ Phase Γ where
  toFun := pull D.toAddMonoidHom
  invFun := pull D.symm.toAddMonoidHom
  left_inv χ := phase_ext (fun v => by simp [wave_pull])
  right_inv χ := phase_ext (fun v => by simp [wave_pull])
  measurable_toFun := pull_measurable _
  measurable_invFun := pull_measurable _

def torusEquiv {k : ℕ} (e : Δ ≃+ (Fin k → ℤ)) : (Fin k → Circle) ≃ᵐ Phase Δ where
  toFun := character e
  invFun := coords e
  left_inv := coords_character e
  right_inv := character_coords e
  measurable_toFun := (character_continuous e).measurable
  measurable_invFun := coords_measurable e

namespace Relates

variable {h : ℕ → G →+ ℤ} {h' : ℕ → H →+ ℤ} {r : G →+ ℝ} {r' : H →+ ℝ}
  {s : Scales h r} {s' : Scales h' r'} {ν : Measure (Phase (Full h))}
  {ν' : Measure (Phase (Full h'))} {D : H ≃+ G}
  (d : Relates h h' D) (F : Frame s ν) (E : Frame s' ν')

def exponent : (Fin E.k → ℤ) ≃+ (Fin F.k → ℤ) := (E.e.symm.trans d.full).trans F.e

def polys : Polys E.k ≃+* Polys F.k :=
  AddMonoidAlgebra.mapDomainRingEquiv ℂ (d.exponent F E)

def torus : (Fin F.k → Circle) ≃ᵐ (Fin E.k → Circle) :=
  ((torusEquiv F.e).trans (pullEquiv d.full)).trans (torusEquiv E.e).symm

omit [BorelSpace Circle] in
theorem exponent_gain (x : H) : d.exponent F E (E.gain x) = F.gain (D x) := by
  change F.e (d.full (E.e.symm (E.e (fullMap h' x)))) = _
  rw [E.e.symm_apply_apply]
  rfl

theorem evaluation_polys (z : Fin F.k → Circle) (p : Polys E.k) :
    evaluation z (d.polys F E p) = evaluation (d.torus F E z) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single a b =>
    rw [polys,AddMonoidAlgebra.mapDomainRingEquiv_single,evaluation,evaluation,
      AddMonoidAlgebra.lift_single,AddMonoidAlgebra.lift_single,
      monomial_character F.e,monomial_character E.e]
    change b • wave (F.e.symm (F.e (d.full (E.e.symm a)))) (character F.e z) =
      b • wave (E.e.symm a)
        (character E.e (coords E.e (pull d.full.toAddMonoidHom (character F.e z))))
    rw [F.e.symm_apply_apply,character_coords]
    rfl

theorem torus_preserves (hp : MeasurePreserving (pull d.full.toAddMonoidHom) ν ν') :
    MeasurePreserving (d.torus F E) (Measure.pi F.μ) (Measure.pi E.μ) := by
  have ht : MeasurePreserving (torusEquiv E.e).symm ν' (Measure.pi E.μ) :=
    (show MeasurePreserving (torusEquiv E.e) (Measure.pi E.μ) ν' from E.circles).symm
  exact ht.comp (hp.comp F.circles)

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']

def change (A : Set (TwistSpace s)) (a : MeasurableSet A) (ha : 0 < F.ρ A)
    (A' : Set (TwistSpace s')) (a' : MeasurableSet A') (ha' : 0 < E.ρ A')
    (hp : MeasurePreserving (pull d.full.toAddMonoidHom) ν ν')
    (he : F.event A =ᵐ[Measure.pi F.μ] (d.torus F E) ⁻¹' E.event A') :
    Change (F.law A a ha) (E.law A' a' ha') (d.polys F E) where
  U := d.torus F E
  good := by
    change Filter.map (d.torus F E) (ae ((Measure.pi F.μ).restrict (F.event A))) =
      ae ((Measure.pi E.μ).restrict (E.event A'))
    rw [MeasurableEquiv.map_ae,Measure.restrict_congr_set he,
      ((d.torus_preserves F E hp).restrict_preimage_emb (d.torus F E).measurableEmbedding _).map_eq]
  ev := d.evaluation_polys F E

end Relates

end IET.Clock

end
