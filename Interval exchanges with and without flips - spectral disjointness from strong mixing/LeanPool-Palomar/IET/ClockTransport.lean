module

public import IET.ClockSplit

/-!
# Transport along changes of the letter lattice

Realizing sequences at the two states need not be synchronized.
Agreement of their eventual integer equalities suffices to transport
the phase law. The rescaled clock is treated separately.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup
open scoped Topology

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {h : ℕ → G →+ ℤ} {k : ℕ → H →+ ℤ} {D : H ≃+ G}

def Relates (h : ℕ → G →+ ℤ) (k : ℕ → H →+ ℤ) (D : H ≃+ G) : Prop :=
  ∀ a z, (∀ᶠ n in atTop, k n a = z) ↔ ∀ᶠ n in atTop, h n (D a) = z

theorem Dichotomy.rebase (d : Dichotomy h) (D : H ≃+ G)
    {s : ℕ → ℕ} (hs : StrictMono s) :
    Dichotomy (fun n => (h (s n)).comp D.toAddMonoidHom) ∧
    Relates h (fun n => (h (s n)).comp D.toAddMonoidHom) D := by
  constructor
  · constructor
    intro a
    rcases d.cases (D a) with ⟨z,hz⟩ | he
    · exact .inl ⟨z,hs.tendsto_atTop.eventually hz⟩
    · exact .inr (he.comp hs.tendsto_atTop)
  · intro a z
    refine ⟨fun hz => ?_,fun hz => hs.tendsto_atTop.eventually hz⟩
    rcases d.cases (D a) with ⟨w,hw⟩ | he
    · obtain ⟨n,hn,hn'⟩ := (hz.and (hs.tendsto_atTop.eventually hw)).exists
      exact hw.mono fun _ hu => hu.trans (hn'.symm.trans hn)
    · obtain ⟨n,hn,hn'⟩ := (hz.and ((he.comp hs.tendsto_atTop).eventually
        (eventually_cofinite_ne z))).exists
      exact False.elim (hn' hn)

theorem Relates.stable_iff (d : Relates h k D) (a : H) :
    a ∈ stable k ↔ D a ∈ stable h :=
  exists_congr (d a)

theorem Relates.exact_map (d : Relates h k D) :
    (exactRel k).map D.toAddMonoidHom = exactRel h := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (d a 0).mp ha
  · intro hx
    exact ⟨D.symm x, (d _ 0).mpr (by rw [D.apply_symm_apply]; exact hx),D.apply_symm_apply _⟩

def Relates.full (d : Relates h k D) : Full k ≃+ Full h :=
  QuotientAddGroup.congr _ _ D d.exact_map

theorem Relates.full_mk (d : Relates h k D) (a : H) :
    d.full (fullMap k a) = fullMap h (D a) := rfl

theorem Relates.height_eq (d : Relates h k D) (a : stable k) :
    height k a = height h ⟨D a.val,(d.stable_iff _).mp a.property⟩ :=
  unique_height h ((d a.val _).mp (height_spec k a)) (height_spec h ⟨D a.val,(d.stable_iff _).mp a.property⟩)

variable {r : G →+ ℝ} {r' : H →+ ℝ} {b : ℝ}

/-- The unscaled integral times must not be multiplied by b. Only the
limiting *real* clock uses this factor. -/
structure Arrow (h : ℕ → G →+ ℤ) (k : ℕ → H →+ ℤ) (D : H ≃+ G)
    (r : G →+ ℝ) (r' : H →+ ℝ) (b : ℝ) : Prop where
  relates : Relates h k D
  positive : 0 < b
  scaled : ∀ a, r (D a) = b * r' a

theorem Arrow.ker_map (A : Arrow h k D r r' b) :
    r'.ker.map D.toAddMonoidHom = r.ker := by
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩
    change r (D a) = 0
    rw [A.scaled,show r' a = 0 from ha,mul_zero]
  · intro hx
    refine ⟨D.symm x,?_,D.apply_symm_apply _⟩
    have he := A.scaled (D.symm x)
    rw [D.apply_symm_apply,show r x = 0 from hx] at he
    exact (mul_eq_zero.mp he.symm).resolve_left A.positive.ne'

def Arrow.time (A : Arrow h k D r r' b) : Times r' ≃+ Times r :=
  QuotientAddGroup.congr _ _ D A.ker_map

theorem Arrow.time_scaled (A : Arrow h k D r r' b) (v : Times r') :
    clock r (A.time v) = b * clock r' v := by
  obtain ⟨a,rfl⟩ := mk'_surjective r'.ker v
  exact A.scaled a

theorem Arrow.project (A : Arrow h k D r r' b) (s : Scales h r) (s' : Scales k r')
    (a : Full k) : s.project (A.relates.full a) = A.time (s'.project a) := by
  obtain ⟨a,rfl⟩ := mk'_surjective (exactRel k) a
  rfl

variable {σ : Measure Frequency} {μ : Measure (Phase (Full h))}
  {ν : Measure (Phase (Full k))}

theorem Relates.preserves [Countable H] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (d : Relates h k D) (dh : Dichotomy h) (dk : Dichotomy k) (hσ : Rajchman σ)
    (m : HasMoments σ h (fullMap h) μ) (n : HasMoments σ k (fullMap k) ν) :
    MeasurePreserving (pull d.full.toAddMonoidHom) μ ν := by
  let _ : Countable (Full k) := (mk'_surjective (exactRel k)).countable
  refine ⟨pull_measurable _,moment_ext ?_⟩
  intro x
  obtain ⟨a,rfl⟩ := mk'_surjective (exactRel k) x
  rw [integral_map (pull_measurable _).aemeasurable (wave _).continuous.aestronglyMeasurable]
  change (∫ χ, wave (fullMap h (D a)) χ ∂μ) = ∫ χ, wave (fullMap k a) χ ∂ν
  by_cases ha : a ∈ stable k
  · let y : stable k := ⟨a,ha⟩
    let z : stable h := ⟨D a,(d.stable_iff a).mp ha⟩
    exact (m.stable_moment z).trans ((congrArg (fun i => spectralFourier σ (.ofAdd i))
      (d.height_eq y).symm).trans (n.stable_moment y).symm)
  · rw [n.escaping_moment dk hσ a ha,m.escaping_moment dh hσ (D a) (mt (d.stable_iff a).mpr ha)]

end IET.Clock

end
