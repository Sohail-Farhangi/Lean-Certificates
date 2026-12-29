module
public import Katznelson.Force

/-! Directed comparison: the auxiliary graph may depend on the test; the orbit measures cannot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

structure Diagram (D : ℕ → Archive) (L : ℕ → ℕ) (η : ℕ → ℝ≥0∞) (p : Profile) (m : ℕ) where
  A : Fin m → Type
  B : Fin m → Type
  [finA : ∀ i, Fintype (A i)]
  [finB : ∀ i, Fintype (B i)]
  [neA : ∀ i, Nonempty (A i)]
  [neB : ∀ i, Nonempty (B i)]
  high : ∀ i, A i → A i → Prop
  aux : ℕ → ∀ i, B i → B i → Prop
  label : Tuple A → Tuple B → ℤ
  size : ∀ i, High (high i)
    (2 ^ (m ^ 3 * Fintype.card (Tuple B) * Fintype.card (Later A i)))
  thin : ∀ u i, Thin (aux u i) (η i.val)
  realize : ∀ u (x : Tuple A) (y : Tuple B) i a b, high i (x i) a → aux u i (y i) b →
    (D u).step L p i.val (label (update x i a) (update y i b) - label x y)

attribute [instance] Diagram.finA Diagram.finB Diagram.neA Diagram.neB


variable {D : ℕ → Archive} {L : ℕ → ℕ} {η : ℕ → ℝ≥0∞} {p : Profile} {m : ℕ}
variable {X : Type} [TopologicalSpace X] {T : System X}

def Avoids (D : ℕ → Archive) (L : ℕ → ℕ) (p : Profile) (T : System X)
    (E : ℕ → ℕ → Set X) : Prop :=
  ∀ j i t, (D (Nat.unpair j).1).step L p i t → ∀ x ∈ E j i, T t x ∉ E j i

namespace Diagram

theorem common (d : Diagram D L η p m) (T : System X) (w : X)
    (E : ℕ → ℕ → Set X) (ha : Avoids D L p T E) :
    ∃ x : Tuple d.A, ∀ (j i s : Fin m) (y : Tuple d.B) (u v : d.B i),
      d.aux (Nat.unpair j.val).1 i u v →
      T (d.label x (update y i u) + s.val) w ∈ E j i →
      T (d.label x (update y i v) + s.val) w ∉ E j i := by
  classical
  let ListType := Tuple d.B → Fin m → Fin m → Fin m → Bool
  let f : Tuple d.A → ListType := fun x y j i s =>
    decide (T (d.label x y + s.val) w ∈ E j i)
  have hsize (i : Fin m) : High (d.high i)
      (Fintype.card ListType ^ Fintype.card (Later d.A i)) := by
    have he : Fintype.card ListType = 2 ^ (m^3 * Fintype.card (Tuple d.B)) := by
      simp only [ListType,Fintype.card_fun, Fintype.card_bool,Fintype.card_fin,← pow_mul]
      congr 1
      ring
    rw [he,← pow_mul]
    exact d.size i
  obtain ⟨x,hx⟩ := freeze hsize f
  refine ⟨x,?_⟩
  intro j i s y u v he hu hv
  obtain ⟨a,ha',hf⟩ := hx i
  have hr := d.realize (Nat.unpair j.val).1 x (update y i u) i a v ha' (by rw [update_self]; exact he)
  rw [update_idem] at hr
  have hg := congrFun (congrFun (congrFun (congrFun hf (update y i v)) j) i) s
  simp only [f,decide_eq_decide] at hg
  apply ha j i _ hr _ hu
  rw [← T.add,← add_assoc, sub_add_cancel]
  exact hg.mp hv

variable [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X]

theorem start_by {n : ℕ} (d : Diagram D L η p (n+1))
    {ε : ℕ → ℕ → ℝ≥0∞} (small : ∀ u i, Thin (d.aux u i) (ε u i.val))
    (T : System X) (w : X)
    (E : ℕ → ℕ → Set X) (ha : Avoids D L p T E) :
    ∃ μ : ProbabilityMeasure X, ∀ j ≤ n, ∀ i ≤ n,
      (T.orbitLaw μ n : Measure X) (E j i) ≤ ε (Nat.unpair j).1 i := by
  obtain ⟨x,hx⟩ := d.common T w E ha
  let pt (y : Tuple d.B) := T (d.label x y) w
  refine ⟨sample pt, fun j hj i hi => ?_⟩
  apply mix_bound
  intro s hs
  let i' : Fin (n+1) := ⟨i,by omega⟩
  let j' : Fin (n+1) := ⟨j,by omega⟩
  let s' : Fin (n+1) := ⟨s,Finset.mem_range.mp hs⟩
  let dest := fun y => T (d.label x y + s) w
  have he : T.translates (sample pt) s = sample dest := by
    unfold System.translates sample
    rw [mix_map _ _ (T.cont _).measurable]
    have he' (y : Tuple d.B) : (point (pt y)).map (T s) = point (dest y) := by
      rw [point_map (T.cont _).measurable, show T s (pt y) = dest y by
        unfold pt dest; rw [← T.add,add_comm]]
    simp_rw [he']
  rw [he]
  exact thin_sample (small (Nat.unpair j).1 i') dest _ (hx j' i' s')

theorem start {n : ℕ} (d : Diagram D L η p (n+1)) (T : System X) (w : X)
    (E : ℕ → ℕ → Set X) (ha : Avoids D L p T E) :
    ∃ μ : ProbabilityMeasure X, ∀ j ≤ n, ∀ i ≤ n,
      (T.orbitLaw μ n : Measure X) (E j i) ≤ η i :=
  d.start_by (ε := fun _ => η) d.thin T w E ha
end Diagram

def Available (D : ℕ → Archive) (L : ℕ → ℕ) (η : ℕ → ℝ≥0∞) (p : Profile) :=
  ∀ m, 0 < m → Nonempty (Diagram D L η p m)

theorem Available.test [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X]
    [CompactSpace X] [Nonempty X] (hd : Available D L η p) (hη : ∑' i, η i ≠ ∞)
    {E : ℕ → ℕ → Set X} (ho : ∀ j i, IsOpen (E j i)) (ha : Avoids D L p T E) :
    ∃ μ, T.ErgodicLaw μ ∧ ∀ j, Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  obtain ⟨w⟩ := ‹Nonempty X›
  choose ρ hρ using fun n =>
    (Classical.choice (hd (n+1) (by omega))).start T w E ha
  obtain ⟨limit,hi,φ,hφ,hw⟩ := T.weak_limit ρ
  apply System.ergodic_tests ho hη hi
  intro j i
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (ho j i)).trans
  refine liminf_le_of_frequently_le ?_
  exact Eventually.frequently ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (max j i))).mono
    (fun n hn => hρ (φ n) j ((le_max_left _ _).trans hn) i ((le_max_right _ _).trans hn)))

end Katznelson.Eleven
end
