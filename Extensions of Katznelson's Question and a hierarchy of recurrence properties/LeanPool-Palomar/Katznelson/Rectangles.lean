module
public import Katznelson.Diagram

/-! Countable rectangle tests for the graph laws. -/
@[expose] public section
noncomputable section
namespace Katznelson
open TopologicalSpace Filter Topology MeasureTheory Set
open scoped ENNReal
variable {X : Type} [TopologicalSpace X]

structure Rectangles (X : Type) [TopologicalSpace X] where
  V : ℕ → Set X
  W : ℕ → Set X
  left : ∀ j, IsOpen (V j)
  right : ∀ j, IsOpen (W j)
  basis : ∀ z : X × X, ∀ U ∈ 𝓝 z, ∃ j, z ∈ (V j ×ˢ W j) ∧ V j ×ˢ W j ⊆ U

theorem rectangles (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [Nonempty X] : Nonempty (Rectangles X) := by
  obtain ⟨b,hb,_,hB⟩ := exists_countable_basis X
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A,hA,_⟩ := hB.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  have : Nonempty b := ⟨⟨A,hA⟩⟩
  have : Countable b := hb.to_subtype
  obtain ⟨f,hf⟩ := exists_surjective_nat (b × b)
  refine ⟨fun j => (f j).1.val,fun j => (f j).2.val,fun j => hB.isOpen (f j).1.property,
    fun j => hB.isOpen (f j).2.property,?_⟩
  rintro ⟨x,y⟩ U hU
  obtain ⟨v,hv,w,hw,hvw⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V,hV,hx,hV'⟩ := hB.mem_nhds_iff.mp hv
  obtain ⟨W,hW,hy,hW'⟩ := hB.mem_nhds_iff.mp hw
  obtain ⟨j,hj⟩ := hf (⟨V,hV⟩,⟨W,hW⟩)
  refine ⟨j,?_⟩
  rw [hj]
  exact ⟨⟨hx,hy⟩,(prod_mono hV' hW').trans hvw⟩

variable (D : Archive) (T : System X) (p : Profile) (L : ℕ → ℕ) (B : Rectangles X)

def Rectangles.box (j : ℕ) := B.V j ×ˢ B.W j

theorem Rectangles.open_box (j : ℕ) : IsOpen (B.box j) := (B.left j).prod (B.right j)

open Classical in
def bad (j i : ℕ) : Set X :=
  if Disjoint (B.box j) (D.powers T (D.question i) (p (D.question i)) i) then
    B.V j ∩ (T (L i) ⁻¹' B.W j)
  else ∅

theorem bad_open (j i : ℕ) : IsOpen (bad D T p L B j i) := by
  unfold bad
  split
  · exact (B.left j).inter ((B.right j).preimage (T.cont _))
  · exact isOpen_empty

theorem bad_avoids : Avoids D L p T (bad D T p L B) := by
  rintro j i z ⟨a,ha,hi,hb,hd⟩ x hx hy
  unfold bad at hx hy
  split at hx
  · rename_i hw
    rw [ite_eq_left hw] at hy
    apply disjoint_left.mp hw (show (x,T (L i) (T z x)) ∈ B.box j from ⟨hx.1,hy.2⟩)
    exact ⟨a.d,⟨a,ha,congrArg D.question hi,hb,hi.ge,rfl⟩,by simp [hd,T.add]⟩
  · exact hx

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
def graphLaw (μ : ProbabilityMeasure X) (l : ℕ) : ProbabilityMeasure (X × X) :=
  μ.map (fun x => (x,T l x))

theorem graphLaw_apply (μ : ProbabilityMeasure X) (l j : ℕ) :
    (graphLaw T μ l : Measure (X × X)) (B.box j) =
      (μ : Measure X) (B.V j ∩ (T l ⁻¹' B.W j)) := by
  exact μ.map_apply' (continuous_id.prodMk (T.cont _)).measurable.aemeasurable
    (B.open_box j).measurableSet

def Carries (D : Archive) (T : System X) (L : ℕ → ℕ) (p : Profile)
    (μ : ProbabilityMeasure X) : Prop :=
  ∀ k, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ n in atTop, D.question (φ n) = k) →
    ∀ ν : ProbabilityMeasure (X × X),
      Tendsto (fun n => graphLaw T μ (L (φ n))) atTop (𝓝 ν) →
      ∀ᵐ z ∂(ν : Measure (X × X)), z ∈ D.relation T k (p k)

variable [MetrizableSpace X]

theorem supports {μ : ProbabilityMeasure X}
    (ht : ∀ j, Tendsto (fun i => (μ : Measure X) (bad D T p L B j i)) atTop (𝓝 0)) :
    Carries D T L p μ := by
  intro k φ hφ hk ν hw
  have hn (j u : ℕ) (hd : Disjoint (B.box j) (D.powers T k (p k) u)) :
      (ν : Measure (X × X)) (B.box j) = 0 := by
    have he : Tendsto (fun n => (graphLaw T μ (L (φ n)) : Measure (X × X)) (B.box j))
        atTop (𝓝 0) := by
      apply ((ht j).comp hφ).congr'
      filter_upwards [hk,hφ.eventually (eventually_ge_atTop u)] with n hnk hnu
      rw [Function.comp_apply,bad,graphLaw_apply,hnk,ite_eq_left]
      apply hd.mono_right
      rintro z ⟨d,⟨a,ha,hq,hb,hi,hv⟩,hz⟩
      exact ⟨d,⟨a,ha,hq,hb,hnu.trans hi,hv⟩,hz⟩
    exact nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      hw (B.open_box j)).trans he.liminf_eq.le)

  have hh : ∀ᵐ z ∂(ν : Measure (X × X)), ∀ j u : ℕ,
      Disjoint (B.box j) (D.powers T k (p k) u) → z ∉ B.box j := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun u => ?_
    by_cases hs : Disjoint (B.box j) (D.powers T k (p k) u)
    · simp only [hs,true_implies,ae_iff,not_not]
      exact hn j u hs
    · simp [hs]
  filter_upwards [hh] with z hz
  apply mem_iInter.mpr
  intro u
  by_contra h
  obtain ⟨j,hj,hs⟩ := B.basis z _ (isClosed_closure.isOpen_compl.mem_nhds h)
  exact hz j u (disjoint_left.mpr fun _ he hf => hs he (subset_closure hf)) hj

theorem force [CompactSpace X] [Nonempty X] {η : ℕ → ℝ≥0∞}
    (hη : ∑' i, η i ≠ ∞) (h : Available D L η p) :
    ∃ μ, T.ErgodicLaw μ ∧ Carries D T L p μ := by
  obtain ⟨b⟩ := rectangles X
  obtain ⟨μ,he,ht⟩ := h.test hη (bad_open D T p L b) (bad_avoids D T p L b)
  exact ⟨μ,he,supports D T p L b ht⟩

end Katznelson
end
