module

public import IET.LocalBlock

/-! # Numerical and measure transport by the common-frame arrow -/

@[expose] public section
noncomputable section
namespace IET.Clock.Gauge

open IET.Boundary IET.Hierarchy Filter MeasureTheory Set Mixing

variable {G : Type*} [AddCommGroup G] {k c t : ℕ} (E : Gauge G k c t)
  {B C D : G ≃+ G} {ν ν' : Measure (Phase G)} {r r' : G →+ ℝ} {b : ℝ}

def step (B C D : G ≃+ G) := E.transition (C.symm.trans (D.trans B))

variable {E}
  (h : (E.move B).Valid ν r) (h' : (E.move C).Valid ν' r')
  (hp : MeasurePreserving (pull D.toAddMonoidHom) ν ν')
  (hb : 0 < b) (hr : ∀ a, r (D a) = b * r' a)

include h h' hp hb hr

theorem step_full (a : G) :
    (E.step B C D).full ((E.move C).q a) = (E.move B).q (D a) := by
  have hq (v : G) : (E.move C).q v = 0 ↔ (E.move B).q (D v) = 0 := by
    rw [← AddMonoidHom.mem_ker,← AddMonoidHom.mem_ker,h.exact,h'.exact]
    exact pull_annihilator hp v
  have ht (v : G) : (E.move C).time v = 0 ↔ (E.move B).time (D v) = 0 := by
    rw [← AddMonoidHom.mem_ker,← AddMonoidHom.mem_ker,h.ker,h'.ker,
      AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hr,mul_eq_zero, or_iff_right hb.ne']
  let L := C.symm.trans (D.trans B)
  have h₁ (v : G) : E.q v = 0 ↔ E.q (L v) = 0 := by
    have he := hq (C.symm v)
    change E.q (C (C.symm v)) = 0 ↔ E.q (L v) = 0 at he
    rwa [C.apply_symm_apply] at he
  have h₂ (v : G) : E.time v = 0 ↔ E.time (L v) = 0 := by
    have he := ht (C.symm v)
    change E.time (C (C.symm v)) = 0 ↔ E.time (L v) = 0 at he
    rwa [C.apply_symm_apply] at he
  have he := E.transition_spec L h₁ h₂ (C a)
  change (E.step B C D).full (E.q (C a)) = E.q (B (D (C.symm (C a)))) at he
  rw [C.symm_apply_apply] at he
  exact he

theorem step_time (a : G) :
    (E.step B C D).time ((E.move C).time a) = (E.move B).time (D a) := by
  change (E.step B C D).time (snd E.e ((E.move C).q a)) = snd E.e ((E.move B).q (D a))
  rw [← Block.triangular, step_full h h' hp hb hr]

theorem step_period (v : Lattice t) :
    (E.move B).period r ((E.step B C D).time v) = b * (E.move C).period r' v := by
  have hs : Function.Surjective (E.move C).time := fun u => ⟨_,(E.move C).time_section u⟩
  obtain ⟨a,rfl⟩ := hs v
  rw [step_time h h' hp hb hr, h.period_time,h'.period_time,hr]

variable [Countable G] [IsProbabilityMeasure ν]

theorem step_preserving :
    MeasurePreserving (pull (E.step B C D).full.toAddMonoidHom)
      ((E.move B).fullLaw ν) ((E.move C).fullLaw ν') := by
  have ht := ((E.move C).full_preserving ν').comp (hp.comp h.push)
  have he : pull (E.move C).l ∘ pull D.toAddMonoidHom ∘ pull (E.move B).q =
      ⇑(pull (E.step B C D).full.toAddMonoidHom) := by
    funext χ
    apply phase_ext
    intro v
    change wave ((E.move B).q (D ((E.move C).l v))) χ = wave ((E.step B C D).full v) χ
    rw [← step_full h h' hp hb hr, (E.move C).section_eq]
  rw [he] at ht
  exact ht

theorem step_twist :
    MeasurePreserving (E.step B C D).twistEquiv
      ((E.move B).twistLaw ν) ((E.move C).twistLaw ν') :=
  Clock.twist_preserving E.e E.e _ _ (E.step B C D).triangular
    (step_preserving h h' hp hb hr)

end IET.Clock.Gauge
end
