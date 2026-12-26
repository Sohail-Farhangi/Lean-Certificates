module

public import IET.LocalAlign
public import IET.LocalLawPolynomial

/-! # Fixed coordinates for both quotients of the letter group -/

@[expose] public section
noncomputable section
namespace IET.Clock

open IET.Boundary IET.Hierarchy Filter MeasureTheory Set Mixing QuotientAddGroup

abbrev Lattice (n : ℕ) := Fin n → ℤ

structure Gauge (G : Type*) [AddCommGroup G] (k c t : ℕ) where
  q : G →+ Lattice k
  l : Lattice k →+ G
  section_eq : ∀ v, q (l v) = v
  e : Lattice k ≃+ Lattice c × Lattice t

variable {G X : Type*} [AddCommGroup G] {k c t : ℕ}

namespace Gauge
variable (E : Gauge G k c t) {ν : Measure (Phase G)} {r : G →+ ℝ}

def π := snd E.e

def time : G →+ Lattice t := E.π.comp E.q

def period (r : G →+ ℝ) : Lattice t →+ ℝ := r.comp (E.l.comp (inr E.e))

theorem surjective : Function.Surjective E.q :=
  fun v => ⟨E.l v, E.section_eq v⟩

theorem time_section (v : Lattice t) : E.time (E.l (inr E.e v)) = v := by
  change E.π (E.q _) = _
  rw [E.section_eq]
  exact congrArg Prod.snd (E.e.apply_symm_apply (0,v))

structure Valid (ν : Measure (Phase G)) (r : G →+ ℝ) : Prop where
  exact : E.q.ker = annihilator ν
  ker : E.time.ker = r.ker

variable {E}

theorem Valid.period_time (h : E.Valid ν r) (v : G) : E.period r (E.time v) = r v := by
  change r (E.l (inr E.e (E.time v))) = _
  rw [← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker, ← h.ker,
    AddMonoidHom.mem_ker, map_sub, E.time_section,sub_self]

theorem Valid.injective (h : E.Valid ν r) : Function.Injective (E.period r) := by
  intro a b hab
  change r (E.l (inr E.e a)) = r (E.l (inr E.e b)) at hab
  rw [← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker, ← h.ker,
    AddMonoidHom.mem_ker, map_sub, E.time_section,E.time_section,sub_eq_zero] at hab
  exact hab

variable (E)

def move (D : G ≃+ G) : Gauge G k c t where
  q := E.q.comp D.toAddMonoidHom
  l := D.symm.toAddMonoidHom.comp E.l
  section_eq v := by
    change E.q (D (D.symm (E.l v))) = _
    rw [D.apply_symm_apply, E.section_eq]
  e := E.e

theorem aligned (h : E.Valid ν r) {D : G ≃+ G} {ν' : Measure (Phase G)} {r' : G →+ ℝ}
    (hd : Align (annihilator ν',r'.ker) (annihilator ν,r.ker) D) :
    (E.move D).Valid ν' r' := by
  constructor
  · ext a
    exact ((hd a).1.trans (by rw [← h.exact]; rfl)).symm
  ext a
  exact ((hd a).2.trans (by rw [← h.ker]; rfl)).symm

end Gauge

variable [MeasurableSpace Circle] [BorelSpace Circle] [Module.Finite ℤ G]

theorem Witness.gauge {ν : Measure (Phase G)} {r : G →+ ℝ} (W : Witness r ν) :
    ∃ (k c t : ℕ) (E : Gauge G k c t), E.Valid ν r := by
  let F := W.model.frame
  let p := W.model.s.project
  have := finite_quotient r.ker
  have := (clock_saturated r).torsionFree
  have := finite_quotient (exactRel W.h)
  have := (exact_saturated W.h).torsionFree
  have he : Function.Surjective (fst F.u) := by
    intro x
    exact ⟨F.u.symm (x,0),congrArg Prod.fst (F.u.apply_symm_apply _)⟩
  have : Module.Finite ℤ p.ker := Module.Finite.of_surjective (fst F.u).toIntLinearMap he
  have : Module.IsTorsionFree ℤ p.ker := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a x hx
    have he' : a • x.val = 0 := congrArg Subtype.val hx
    exact (smul_eq_zero.mp he').imp_right fun hh => Subtype.ext hh
  obtain ⟨c,B⟩ := (Module.basisOfFiniteTypeTorsionFree' : Σ n, Module.Basis (Fin n) ℤ p.ker)
  obtain ⟨t,A⟩ := (Module.basisOfFiniteTypeTorsionFree' : Σ n, Module.Basis (Fin n) ℤ (Times r))
  obtain ⟨l,hl⟩ := section_exists F.gain F.gain_surjective
  let u := F.u.trans (AddEquiv.prodCongr B.equivFun.toAddEquiv A.equivFun.toAddEquiv)
  let E : Gauge G F.k c t := ⟨F.gain,l,hl,F.e.symm.trans u⟩
  refine ⟨_,_,_,E,?_⟩
  constructor
  · rw [W.kernel]
    exact AddSubgroup.ext F.gain_eq_zero
  ext a
  change A.equivFun (snd F.u (F.e.symm (F.e (fullMap W.h a)))) = 0 ↔ a ∈ r.ker
  rw [F.e.symm_apply_apply,F.projection,W.model.s.project_mk,
    map_eq_zero_iff _ A.equivFun.injective]
  exact eq_zero_iff a

variable [Countable G] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {R : X → X}

theorem gauge_family (hR : Ergodic R μ) (r : X → G →+ ℝ) (ν : X → Measure (Phase G))
    (hr : ∀ v, Measurable (fun x => r x v)) (hm : Measurable ν)
    (D : X → G ≃+ G) (hp : ∀ x, MeasurePreserving (pull (D x).toAddMonoidHom) (ν x) (ν (R x)))
    (ht : ∀ x v, r (R x) v = 0 ↔ r x (D x v) = 0)
    (hw : ∀ x, Nonempty (Witness (r x) (ν x))) :
    ∃ (k c t : ℕ) (E : Gauge G k c t) (B : X → G ≃+ G),
      (∀ F, MeasurableSet {x | B x = F}) ∧
      ∀ᵐ x ∂μ, (E.move (B x)).Valid (ν x) (r x) := by
  obtain ⟨x₀,B,hB,ha⟩ := align_law_ae hR r ν hr hm D hp ht
  obtain ⟨k,c,t,E,hE⟩ := (hw x₀).some.gauge
  exact ⟨k,c,t,E,B,hB,ha.mono fun _ h => E.aligned hE h⟩

end IET.Clock
end
