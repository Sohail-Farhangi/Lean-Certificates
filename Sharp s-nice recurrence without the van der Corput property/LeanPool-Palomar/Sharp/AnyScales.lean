module

public import Sharp.Wrap
public import Sharp.Orbit

/-! # The recurrence argument needs no lacunarity of the dilations -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

theorem Block.gap_identity (b : Block) : b.p * ((b.n : ℝ) - b.d) = b.n := by
  have hp := b.pos
  rw [b.dist]
  field_simp
  ring

variable {s : ℝ} {b : ℕ → Block}

theorem crt_escape (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (hn : Tendsto (fun j => (b j).n) atTop atTop)
    (m : ∀ j, Moduli (b j).n) (N : ℕ) :
    ∀ᶠ j in atTop, ∀ r ∈ (m j).D (b j).d, N < r := by
  have hnr : Tendsto (fun j => ((b j).n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hp.eventually_lt_const (lt_add_one s),
    hnr.eventually (eventually_gt_atTop ((s+1)*(N+1)))] with j hj hj'
  intro r hr
  by_contra! h
  have hc : (b j).n ≤ (b j).d + N + 1 := by have := (m j).D_large hr; omega
  have hc' : ((b j).n:ℝ) ≤ (b j).d + (N:ℝ) + 1 := by exact_mod_cast hc
  exact hj'.not_ge (calc
    ((b j).n:ℝ) = (b j).p * (((b j).n:ℝ) - (b j).d) := (b j).gap_identity.symm
    _ ≤ (b j).p * (N+1) := mul_le_mul_of_nonneg_left (by linarith) (b j).pos.le
    _ ≤ (s+1)*(N+1) := mul_le_mul_of_nonneg_right hj.le (by positivity))

/-- The observation after (2.7): the recurrence property is independent of scale growth. -/
theorem nice_arbitrary_scales (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (hn : Tendsto (fun j => (b j).n) atTop atTop)
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (m : ∀ j, Moduli (b j).n) (D : ℕ → ℕ) (hd : ∀ j, 0 < D j) :
    Nice {r | ∃ j, ∃ w ∈ (m j).D (b j).d, r = D j * w} s := by
  intro X _ _ μ _ T hT A hA ha u hu F hf
  let φ := fun j x => D j * (m j).φ x
  let U := fun j x => (T : X → X)^[φ j x] ⁻¹' A
  choose x y hxy hmax using fun j => (b j).max_edge (U j) μ
  let M := fun j => μ.real (U j (x j) ∩ U j (y j))
  have ht : ∀ᶠ j in atTop, u < M j := tensor_eventually ha hp he
    (fun _ => measureReal_nonneg) (fun j => (b j).tensor
      (fun v => (hT.iterate (φ j v)).measurable hA)
      (fun v => (hT.iterate (φ j v)).measureReal_preimage hA.nullMeasurableSet) (hmax j)) hu
  obtain ⟨N,hN⟩ := hf.bddAbove
  obtain ⟨j,hj,hlarge⟩ := (ht.and (crt_escape hp hn m N)).exists
  have h := (m j).edge (b j).dp (hxy j)
  have eq : Nat.dist (φ j (x j)) (φ j (y j)) =
      D j * Nat.dist ((m j).φ (x j)) ((m j).φ (y j)) := Nat.dist_mul_left ..
  refine ⟨_,⟨j,_,h,eq⟩,fun e => ?_,?_⟩
  · exact (hlarge _ h).not_ge ((Nat.le_mul_of_pos_left _ (hd j)).trans (eq ▸ hN e))
  · exact hj.trans_eq (orbit_gap hT hA _ _).symm

end Sharp
