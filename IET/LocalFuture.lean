module

public import IET.LocalItinerary
public import IET.LocalChart

/-!
# A full geometric induction supplies the future adjoint partition
-/

@[expose] public section
noncomputable section

namespace IET.Chart.Induction

open Filter MeasureTheory Set IET.Compress IET.Return
open scoped Topology Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] {L : Layout ι} {P : Layout κ}
  {C : Base} (I : Induction L P C)

/-- The successor of a level pulls back to that level, modulo zero.
Only the regular part of the exchange needs to be injective. -/
theorem level_move (j : κ) (l : ℕ) (hl : l < (I.word j).length) :
    L.map ⁻¹' I.level j (l+1) =ᵐ[uniform] I.level j l := by
  have he : I.level j (l+1) = L.map '' I.level j l := by
    simp only [level, image_image, Function.iterate_succ']
    rfl
  rw [he]
  filter_upwards [L.regular_full] with x hx
  apply propext
  constructor
  · rintro ⟨y,hy,he⟩
    have hr := Layout.regular_at (I.level_label j ⟨l,hl⟩ hy)
    rwa [← L.model.injective_regular hr hx he]
  · exact fun hm => ⟨_,hm,rfl⟩

abbrev Index := Σ j, Fin (I.word j).length
def band (d : I.Index) : Set ℝ := I.level d.1 d.2.val

theorem band_disjoint : Pairwise (Disjoint on I.band) := by
  rintro ⟨i,l⟩ ⟨j,k⟩ hne
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
  have hz := Prefix.disjoint L.model (I.first_return j hy).toPrefix
    (I.first_return i hx).toPrefix k.isLt l.isLt he
  have hxy : y = x := C.coord_inj hz.1
  subst y
  have hij : i = j := by
    by_contra hij
    exact disjoint_left.mp (P.disjoint hij) hx hy
  subst j
  exact hne (congrArg (Sigma.mk i) (Fin.ext hz.2.symm))

def Area : Prop := C.a * ∑ j, ((I.word j).length : ℝ) * P.w j = 1

theorem total_mass :
    uniform.real (⋃ d, I.band d) = C.a * ∑ j, ((I.word j).length : ℝ) * P.w j := by
  have := uniform_prob
  rw [measureReal_iUnion_fintype I.band_disjoint
    (fun d => I.level_meas _ _ d.2.isLt.le), Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _l : Fin (I.word j).length, C.a * P.w j := Finset.sum_congr rfl
      (fun l _ => I.level_mass _ _ l.isLt)
    _ = _ := by simp; ring

theorem cover_bands (ha : I.Area) : ∀ᵐ y ∂uniform, y ∈ ⋃ d, I.band d := by
  have := uniform_prob
  have hm : MeasurableSet (⋃ d, I.band d) :=
    MeasurableSet.iUnion fun d => I.level_meas _ _ d.2.isLt.le
  rw [ae_mem_iff_measure_eq hm.nullMeasurableSet]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change uniform.real (⋃ d, I.band d) = _
  rw [I.total_mass, ha, measure_univ, ENNReal.toReal_one]

theorem band_partition (ha : I.Area) :
    ∀ᵐ y ∂uniform, ∃! d : I.Index, y ∈ I.band d := by
  filter_upwards [I.cover_bands ha] with y hy
  obtain ⟨d,hd⟩ := mem_iUnion.mp hy
  refine ⟨d,hd,fun d' hd' => ?_⟩
  by_contra he
  exact disjoint_left.mp (I.band_disjoint he) hd' hd

theorem bottom_mass : (∑ j, uniform.real (I.level j 0)) = C.a := by
  simp_rw [fun j => I.level_mass j 0 (I.walk j).nonzero]
  rw [← Finset.mul_sum, P.sum, mul_one]

theorem area_of_counts [DecidableEq ι]
    (h : ∀ i, C.a * ∑ j, ((I.word j).count i : ℝ) * P.w j = L.w i) :
    I.Area := by
  have he (w : List ι) : (∑ i, (w.count i : ℝ)) = w.length := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.count_cons, Nat.cast_add, Finset.sum_add_distrib, ih, List.length_cons]
      simp
  unfold Area
  rw [← L.sum]
  simp_rw [← h, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => ((I.word j).count i : ℝ) * P.w j), ← Finset.sum_mul, he]

section SameAlphabet

variable {Q : Layout ι} (J : Induction L Q C)

def floors (ha : J.Area) : Local.Floors uniform L.map L.src J.word where
  level j l := if l < (J.word j).length then J.level j l else ∅
  meas j l := by
    split
    · exact J.level_meas _ _ (by omega)
    · exact MeasurableSet.empty
  move j l hl := by
    rw [ite_eq_left hl, ite_eq_left (show l < (J.word j).length by omega)]
    exact J.level_move _ _ (by omega)
  label j l := by
    rw [ite_eq_left l.isLt]
    exact Eventually.of_forall fun _ hx => J.level_label j l hx
  partition := by
    filter_upwards [J.band_partition ha] with y hy
    simp only [Fin.isLt, ↓reduceIte]
    exact hy
  distinct := Eventually.of_forall fun _ i j hi hj =>
    by_contra fun h => disjoint_left.mp (L.disjoint h) hi hj

theorem floors_mass (ha : J.Area) :
    C.a⁻¹ * ∑ j, uniform.real ((J.floors ha).level j 0) = 1 := by
  have he (j : ι) : (J.floors ha).level j 0 = J.level j 0 :=
    ite_eq_left (J.walk j).nonzero
  simp_rw [he, J.bottom_mass]
  exact inv_mul_cancel₀ C.pos.ne'

end SameAlphabet

end IET.Chart.Induction

end
