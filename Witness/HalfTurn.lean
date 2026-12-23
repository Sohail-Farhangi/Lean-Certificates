module
public import Witness.OrbitSum
public import Witness.Budget
/-! The vertical displacement is close to a half-turn on a *common*
compact horizontal set for all directions in a word. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ} {W : Words T e} {P : ℕ → ℕ} {a b : C1}
namespace Score
variable (D : Score W P a b)

def E (j : ℕ) := (fun x : C1 => D.q j • x) ⁻¹' safe (T j) (e j)

theorem E_closed (j : ℕ) : IsClosed (D.E j) :=
  (safe_closed _ _).preimage (continuous_const_smul _)

theorem E_mass (ha : ∀ i, Accurate (T i) (e i)) (he : ∀ i, 0 < e i)
    (hu : ∀ i, e i < 1) (j : ℕ) : 1-2*e j ≤ m.real (D.E j) := by
  rw [E,(circle_scaling (D.positive j)).measureReal_preimage
    (safe_closed _ _).measurableSet.nullMeasurableSet]
  exact (safe_mass (ha j) (he j) (hu j)).le

theorem E_good {r : ℝ} (ha : ∀ i, Accurate (T i) (e i)) (he : Budget e r)
    (hu : ∀ i, e i < 1) :
    1-2*r < m.real (⋂ j, D.E j) ∧ ∀ᵐ x ∂m, ∀ᶠ j in atTop, x ∈ D.E j :=
  (he.scale (show (0:ℝ)<2 by norm_num)).good (fun j => (D.E_closed j).measurableSet)
    (D.E_mass ha he.positive hu)


theorem flip_error {j d : ℕ} (hd : d ∈ (T j).moves) {x : C1} (hx : x ∈ D.E j) :
    ‖wrap (D.F (j+1) (x+(P j*d) • a) - D.F (j+1) x) - half‖ < 4*e j := by
  have hh := ((T j).small d hd).2
  let u := (P j*d) • a
  have hp : |D.F j (x+u) - D.F j x| < e j := (D.move j).previous d hh x
  have he := (W j).shifts (D.q j • x) hx d hd _ ((D.move j).transport d hh)
  let f := (W j).w.atom (D.q j)
  rw [← smul_add] at he
  change ‖wrap (f (x+u) - f x) - half‖ < 3 * e j at he
  rw [D.F_succ,D.F_succ,add_sub_add_comm,map_add,add_sub_assoc]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add ((wrap_le _).trans_lt hp) he).trans_eq (by ring))

theorem vertical (he : Summable e) (hp : ∀ i, 0 < P i) {j d : ℕ}
    (hd : d ∈ (T j).moves) {x : C1} (hx : x ∈ D.E j) :
    ‖(P j*d) • b + wrap (orbitSum D.phi a (P j*d) x) - half‖ <
      5 * e j + remainder e j := by
  obtain ⟨hd₁,hd₂⟩ := (T j).small d hd
  let n := P j*d
  let v := orbitSum D.phi a n x
  let w := D.F (j+1) (x+n • a) - D.F (j+1) x
  have h1 : ‖n • b‖ < e j := (D.move j).vertical d hd₂
  have h2 : ‖wrap (v-w)‖ ≤ remainder e j :=
    (wrap_le _).trans (D.orbit_bound he (Nat.mul_pos (hp j) hd₁) (Nat.mul_le_mul_left _ hd₂.le) x)
  have h3 : ‖wrap w - half‖ < 4*e j := D.flip_error hd hx
  have h4 : n • b + wrap v - half = n • b + (wrap (v-w) + (wrap w-half)) := by
    rw [map_sub]; abel
  change ‖n • b + wrap v - half‖ < _
  rw [h4]
  apply (norm_add_le _ _).trans_lt
  apply (add_le_add le_rfl (norm_add_le _ _)).trans_lt
  linarith
end Score
end Witness.Torus
