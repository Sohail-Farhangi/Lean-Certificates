module

public import Sharp.AnyScales
public import Sharp.Product

/-! # Fixed-modulus and exact maximum forms of the finite-block statements -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {n d : ℕ}

/-- Lemma 3.1 at *any* fixed prime moduli satisfying the strict weight condition.
The Fourier claims here use Haar integrals, not just the coefficient array. -/
theorem Moduli.local_polynomial (m : Moduli n) {s : ℝ} (hs : 2 < s)
    (hw : m.W < (d:ℝ)/(1+alpha s)) :
    ∃ L ≥ m.Q, ∃ a : ℤ → ℝ, Factor L a ∧ Continuous (synth L a) ∧
      (∀ x, synth L a (-x) = synth L a x) ∧
      polyHat (synth L a) 0 = 1 ∧ (∀ r ∈ m.D d, polyHat (synth L a) r = -(alpha s:ℂ)) ∧
      ∀ k : ℤ, L < k.natAbs → polyHat (synth L a) k = 0 := by
  have hp := alpha_pos hs
  rw [lt_div_iff₀ (by positivity),mul_comm] at hw
  obtain ⟨L,hL,a,ha,hv⟩ := build_factor m.Q (m.D d) (fun _ h => ⟨h.1,h.2.1.le⟩)
    (fun i => (coord (m.q i) : Torus)) (fun i => weight (m.q i))
    (fun i => (weight_pos (m.big i)).le) hp hw (fun _ h => m.finite_Fourier h)
  refine ⟨L,hL,a,ha,synth_cont _ _,synth_even _ _,?_,?_,?_⟩
  · rw [ha.fourier,ite_eq_left (zero_in_band L),ha.init, Complex.ofReal_one]
  · intro r hr
    have hk : (r:ℤ) ∈ band L := in_band.mpr (by simpa using hr.2.1.le.trans hL)
    rw [ha.fourier,ite_eq_left hk,hv r hr,Complex.ofReal_neg]
  · intro k hk
    rw [ha.fourier,ite_eq_right (fun e => hk.not_ge (in_band.mp e))]

namespace Block

def times (b : Block) (m : Moduli b.n) (h : ℕ) : Finset ℕ :=
  ((m.D_finite b.d).toFinset).image fun r => h*r

theorem inhabited_times (b : Block) (m : Moduli b.n) (h : ℕ) : (b.times m h).Nonempty :=
  (((m.D_finite b.d).toFinset_nonempty).mpr (m.D_nonempty b.dp b.dn.le)).image _

theorem times_edge (b : Block) (m : Moduli b.n) (h : ℕ) (x y : Cube b.n)
    (he : distH x y = b.d) : Nat.dist (h*m.φ x) (h*m.φ y) ∈ b.times m h := by
  rw [Nat.dist_mul_left]
  exact mem_image_of_mem _ ((m.D_finite b.d).mem_toFinset.mpr (m.edge b.dp he))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {A : Set X}

def maximum (b : Block) (m : Moduli b.n) (h : ℕ) (μ : Measure X) (T : X → X) (A : Set X) :=
  maxReturn μ T A (b.times m h) (b.inhabited_times m h)

theorem maximum_power (b : Block) (m : Moduli b.n) (h : ℕ) (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (k : ℕ) :
    2 ^ (1-b.p) * μ.real A ^ ((k:ℝ)*b.p) - b.err ≤ b.maximum m h μ T A ^ k :=
  block_power hT hA b (fun x => h * m.φ x) _ (b.inhabited_times m h) (b.times_edge m h) k

theorem maximum_liminf (b : ℕ → Block) (m : ∀ i, Moduli (b i).n) (h : ℕ → ℕ)
    {s : ℝ} (hs : 0 < s) (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    μ.real A ^ s ≤ liminf (fun j => (b j).maximum (m j) (h j) μ T A) atTop :=
  block_liminf hT hA hs b hp he (fun j x => h j * (m j).φ x) _
    (fun j => (b j).inhabited_times (m j) (h j)) (fun j => (b j).times_edge (m j) (h j))

end Block

end Sharp
