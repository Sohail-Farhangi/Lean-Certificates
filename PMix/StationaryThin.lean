module

public import PMix.ChargedSpaces
public import PMix.BladeTest
public import PMix.FlagContinuity
public import PMix.FlagComposition

/-! # Stationary nonconcentration reduced to finite invariant families -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M : Square k}
    {ι : Type*} [Fintype ι] {A : ι → Square k}

def blade (z : Flag k δ) := cross (first z) (transverseRow z)

theorem blade_cont (k : ℕ) (δ : ℝ) : Continuous (blade (k := k) (δ := δ)) :=
  (cross_cont k).comp continuous_subtype_val

theorem blade_unit (z : Flag k δ) : ‖blade z‖ = 1 := z.2.1.unit

theorem blade_pre (h : Admissible δ M) (V : Submodule ℝ (Blade k)) :
    advance h ⁻¹' (blade ⁻¹' (V : Set (Blade k))) =
      blade (δ := δ) ⁻¹' (pull M V : Set (Blade k)) := by
  ext z
  change cross (lead M z.1.1) (tangent M z.1.1 z.1.2) ∈ V ↔
    push M (cross z.1.1 z.1.2) ∈ V
  rw [z.2.1.new_cross h,push_cross,V.smul_mem_iff (inv_ne_zero (z.2.1.cross_image h).ne')]

/-- We only ask for avoidance of *decomposable* tests. In particular
there is no irreducibility assumption on the full exterior square. -/
def Separating {ι : Type*} (A : ι → Square k) : Prop :=
  ∀ s : Set (Submodule ℝ (Blade k)), s.Finite →
    (∀ i, MapsTo (pull (A i)) s s) →
    ∀ V ∈ s, Thin V → ∀ x y : Row k, cross x y ∈ V → cross x y = 0

theorem stationary_thin
    {μ : Measure (Flag k δ)} [IsFiniteMeasure μ] {L : WalkLaw ι (Flag k δ)}
    (hL : L.push μ = μ) (hA : ∀ i, Admissible δ (A i))
    (ha : ∀ i, L.move i = advance (hA i)) (h : Separating A)
    {V : Submodule ℝ (Blade k)} (hv : Thin V) :
    μ (blade ⁻¹' (V : Set (Blade k))) = 0 := by
  by_contra hm
  have hp : subspaceCharged μ blade V :=
    ENNReal.toReal_pos hm (measure_ne_top _ _)
  obtain ⟨s,hf,⟨W,hw⟩,hd,ht⟩ := finite_charged hL (blade_cont k δ)
    (D := Thin) (fun _ _ he hh ↦ hh.mono he) ⟨V,hv,hp⟩
    (fun i ↦ pull (A i)) (fun i ↦ pull_rank (hA i).unit)
    (fun i W ↦ by rw [ha]; exact blade_pre (hA i) W)
    (fun i _ hh ↦ hh.pull (hA i).unit)
  obtain ⟨z,hz⟩ := (hd W hw).2.exists_point
  have he : blade z = 0 := h s hf ht W hw (hd W hw).1 _ _ hz
  have hi := blade_unit z
  rw [he,norm_zero] at hi
  exact zero_ne_one hi

theorem test_null
    {μ : Measure (Flag k δ)} [IsFiniteMeasure μ] {L : WalkLaw ι (Flag k δ)}
    (hL : L.push μ = μ) (hA : ∀ i, Admissible δ (A i))
    (ha : ∀ i, L.move i = advance (hA i)) (h : Separating A)
    {a b : Row k} (hab : cross a b ≠ 0) :
    μ {z | test a b (blade z) = 0} = 0 :=
  stationary_thin hL hA ha h (V := LinearMap.ker (test a b))
    ⟨a,b,hab,fun _ hz ↦ hz⟩

end PMix.Wedge
