module
public import IET.TestPath
public import IET.LocalEscape

/-! # The full forward and dual products along a chart path -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics.Mark

open IET.Clock IET.Prefix Filter MeasureTheory Mixing IET.QuotientLine
open IET.Extraction IET.Tests
open scoped Topology Classical Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
  {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)

local notation "Ω" => X T ι σ m c N
local notation "K" => Scalars k
local notation "φ" => algebraMap (Polys k) (Scalars k)

open IET.Slide IET.Coefficient

theorem long_pulls (x : Ω) (n : ℕ) :
    Pulls φ (M.long x n).full (change shift M.fieldStep x n).symm := by
  induction n with
  | zero => exact Pulls.identity
  | succ n ih => exact (M.pulls _).trans ih

variable {M} {x : X T ι σ m c N}

theorem Ready.compatible (h : M.Ready x) (n : ℕ) :
    Slide.Compatible (change shift M.fieldStep x n).symm
      (labels φ (M.gains (shift^[n] x)))
      (labels φ (next (M.gains x) (towerWords (words x) n))) := by
  intro i
  rw [label_val,label_val,← M.long_pulls x n _, AddMonoidAlgebra.mapDomain_single,
    h.gain_long n i]
  rfl

theorem initial (g : ι → Lattice k) (f : ℕ → ι → List ι) :
    Slide.B φ g (towerWords f 0) = 1 := by
  rw [Slide.B,← longProduct_eq,longProduct,Matrix.map_one _ (map_zero _) (map_one _)]

theorem Ready.direct (h : M.Ready x) (n : ℕ) (y : ι → K) :
    travel shift (act M.α) x n y =
      change shift M.fieldStep x n ∘ (Slide.B φ (M.gains x) (towerWords (words x) n) *ᵥ y) := by
  induction n with
  | zero =>
    rw [initial,Matrix.one_mulVec]
    rfl
  | succ n ih =>
    rw [travel,Function.comp_apply,ih]
    let z := shift^[n] x
    change M.fieldStep z ∘ (Slide.B φ (M.gains z) (words x n) *ᵥ
      (change shift M.fieldStep x n ∘
        (Slide.B φ (M.gains x) (towerWords (words x) n) *ᵥ y))) = _
    have h' := along_forward (w' := words x n) (change shift M.fieldStep x n).symm φ _
      (M.long_pulls x n) (h.gain_long n) y
    exact congrArg (fun f => M.fieldStep z ∘ f) h'

theorem Ready.dual (h : M.Ready x) (n : ℕ) (y : ι → K) :
    travel shift (act M.β) x n y =
      change shift M.fieldStep x n ∘ ((tower x).moves n).reverse φ (M.gains x) y := by
  induction n with
  | zero =>
    have h0 := ((tower x).moves 0).reverse_matrix φ (M.gains x) y
    change (Slide.B φ (-(M.gains x)) (towerWords (words x) 0))ᵀ *ᵥ _ = y at h0
    rw [initial,Matrix.transpose_one,Matrix.one_mulVec] at h0
    exact h0.symm
  | succ n ih =>
    rw [travel,Function.comp_apply,ih]
    let z := shift^[n] x
    have h' := along_reverse (change shift M.fieldStep x n).symm ((tower x).moves n) φ
      (M.gains x) (M.long_pulls x n) (h.gain_long n) (slide z) y
    exact congrArg (fun f => M.fieldStep z ∘ f) h'

theorem Ready.positive (h : M.Ready x) (i : ι) : 0 < M.clock x (M.E.π (M.gains x i)) := by
  rw [M.clock_gain x (h 0)]
  exact (state x).minimal.pos _

theorem Ready.coeff (h : M.Ready x) (n : ℕ) (i j : ι) (z : Lattice k) :
    (IET.Prefix.polynomial (M.gains x) (towerWords (words x) n) i j).coeff z ∈
      ({0,1} : Set ℂ) :=
  polynomial_zero_one _ M.E.π (M.clock x) h.positive _ _ _ _

theorem Ready.nontrivial [Nonempty ι] (h : M.Ready x) : ∃ i, M.gains x i ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨i, fun he => ?_⟩
  have hp := h.positive i
  rw [he,map_zero,map_zero] at hp
  exact lt_irrefl _ hp

theorem measurable_rows [Fact (0 < c)] (M : Mark T ι σ m c N k a t)
    (u v : List ι) (q : ι → Lattice k) :
    MeasurableSet {x | upper x = u ∧ lower x = v ∧ M.gains x = q} := by
  have hu : IsOpen {x : Ω | upper x = u} := by
    rw [isOpen_iff_mem_nhds]
    exact fun x hx => (upper_local x).mono fun y hy => hy.trans hx
  have hv : IsOpen {x : Ω | lower x = v} := by
    rw [isOpen_iff_mem_nhds]
    exact fun x hx => (lower_local x).mono fun y hy => hy.trans hx
  have : Countable (Change ι) := countable_automorphisms
  have hg : MeasurableSet {x | M.gains x = q} := by
    have he : {x | M.gains x = q} =
        ⋃ d : Change ι, ⋃ (_ : (M.E.move d).q ∘ letter = q), {x | M.B x = d} := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      exact ⟨fun hx => ⟨M.B x,hx,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩
    rw [he]
    exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ => M.meas d
  exact hu.measurableSet.inter (hv.measurableSet.inter hg)

end IET.Chart.Dynamics.Mark
end
