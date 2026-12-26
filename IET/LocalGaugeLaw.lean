module

public import IET.LocalGauge

/-! # Splitting the actual conditional law in the fixed frame -/

@[expose] public section
noncomputable section
namespace IET.Clock.Gauge

open IET.Boundary IET.Hierarchy IET.QuotientLine Filter MeasureTheory Set Mixing

variable {G : Type*} [AddCommGroup G] {k c t : ℕ} (E : Gauge G k c t)

def fullLaw (ν : Measure (Phase G)) := ν.map (pull E.l)
def twistLaw (ν : Measure (Phase G)) := marginal E.e (E.fullLaw ν)

def insert : Phase (Lattice c) × Phase (Lattice t) → Phase G :=
  pull E.q ∘ assemble E.e

variable {ν : Measure (Phase G)} {r : G →+ ℝ}

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (E.fullLaw ν) := by
  unfold fullLaw
  infer_instance

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (E.twistLaw ν) := by
  unfold twistLaw
  infer_instance

theorem full_preserving (ν : Measure (Phase G)) :
    MeasurePreserving (pull E.l) ν (E.fullLaw ν) :=
  ⟨pull_measurable _,rfl⟩

theorem twist_preserving (ν : Measure (Phase G)) :
    MeasurePreserving (pull (inl E.e) ∘ pull E.l) ν (E.twistLaw ν) :=
  (show MeasurePreserving (pull (inl E.e)) (E.fullLaw ν) (E.twistLaw ν)
    from ⟨pull_measurable _,rfl⟩).comp (E.full_preserving ν)

variable {E} [Countable G] [IsProbabilityMeasure ν] (h : E.Valid ν r)

include h in
omit [Countable G] in
theorem Valid.assemble_preserving [MeasurableSpace Circle]
    (W : Witness r ν) :
    MeasurePreserving (assemble E.e) ((E.twistLaw ν).prod (uniform (Lattice t))) (E.fullLaw ν) := by
  refine ⟨combine_measurable _ _, (product_law _ _ ?_).symm⟩
  intro a ha
  rw [fullLaw, integral_map (pull_measurable _).aemeasurable
    (wave a).continuous.aestronglyMeasurable]
  apply W.zero_off
  intro hz
  have he : E.time (E.l a) = 0 :=
    AddMonoidHom.mem_ker.mp (by rw [h.ker]; exact hz)
  change E.π (E.q (E.l a)) = 0 at he
  rw [E.section_eq] at he
  exact ha he

include h in
theorem Valid.push : MeasurePreserving (pull E.q) (E.fullLaw ν) ν := by
  refine ⟨pull_measurable _, moment_ext ?_⟩
  intro a
  rw [integral_map (pull_measurable _).aemeasurable (wave a).continuous.aestronglyMeasurable,
    fullLaw]
  simp_rw [wave_pull]
  rw [integral_map (pull_measurable _).aemeasurable (wave _).continuous.aestronglyMeasurable]
  have hx : E.l (E.q a) - a ∈ annihilator ν := by
    rw [← h.exact, AddMonoidHom.mem_ker, map_sub, E.section_eq,sub_self]
  apply integral_congr_ae
  filter_upwards [(mem_annihilator _).mp hx] with χ hχ
  change wave (E.l (E.q a)) χ = _
  have hh := wave_add (E.l (E.q a) - a) a χ
  rwa [sub_add_cancel,hχ,one_mul] at hh

include h in
theorem Valid.insert_preserving [MeasurableSpace Circle] (W : Witness r ν) :
    MeasurePreserving E.insert ((E.twistLaw ν).prod (uniform (Lattice t))) ν :=
  h.push.comp (h.assemble_preserving W)

include h in
omit [Countable G] [IsProbabilityMeasure ν] in
theorem Valid.polynomial [MeasurableSpace Circle] [BorelSpace Circle] (W : Witness r ν)
    {p : Polys k} (hp : p ≠ 0) :
    ∀ᵐ χ ∂E.fullLaw ν, evaluation (coords (AddEquiv.refl _) χ) p ≠ 0 :=
  W.polynomial E.q E.l h.exact E.section_eq hp

end IET.Clock.Gauge
end
