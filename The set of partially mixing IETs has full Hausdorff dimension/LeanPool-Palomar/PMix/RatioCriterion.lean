module

public import PMix.AffineShear
public import PMix.StationaryThin

/-! # A finite ratio criterion for the separation property -/
@[expose] public section
noncomputable section
open Matrix Set PMix.Reversal
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {B M N : Square k} {s : Set (Submodule ℝ (Blade k))}
    {ι : Type*} {A : ι → Square k}

theorem Permutes.conjugate (h : Permutes s (B * M * B⁻¹))
    (hb : IsUnit B) (hm : IsUnit M) :
    Permutes (pull B⁻¹ '' s) M := by
  refine ⟨hm,?_⟩
  rintro _ ⟨V,hv,rfl⟩
  refine ⟨_,h.2 hv,?_⟩
  rw [← pull_mul,← pull_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hb),Matrix.one_mul]

/-- The words supplying a ratio can have different lengths. -/
def Ratios (A : ι → Square k) (B : Square k) : Prop :=
  ∀ i : Fin k, ∃ (a : ℝ) (l v : List ι), a ≠ 0 ∧
    multiply A l * (multiply A v)⁻¹ = B * shear ℝ i a * B⁻¹

theorem Ratios.axes (h : Ratios A B) (hb : IsUnit B) (hA : ∀ i, IsUnit (A i))
    (hs : s.Finite) (ht : ∀ i, MapsTo (pull (A i)) s s) :
    ∀ i : Fin k, ∃ a : ℝ, a ≠ 0 ∧ Permutes (pull B⁻¹ '' s) (shear ℝ i a) := by
  intro i
  obtain ⟨a,l,v,ha,he⟩ := h i
  have hp (w) : Permutes s (multiply A w) := Permutes.words (fun j ↦ ⟨hA j,ht j⟩) w
  have hc := (hp l).mul ((hp v).inverse hs)
  rw [he] at hc
  refine ⟨a,ha,hc.conjugate hb ?_⟩
  rw [← bend_axis]
  exact bend_unit (transpose_form _ _) _ _

theorem Ratios.separating (h : Ratios A B) (hb : IsUnit B)
    (hA : ∀ i, IsUnit (A i)) (hk : Even k) : Separating A := by
  intro s hs ht V hv hthin x y hz
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hb
  have hi : IsUnit B⁻¹ :=
    ⟨⟨B⁻¹,B,Matrix.nonsing_inv_mul _ hd,Matrix.mul_nonsing_inv _ hd⟩,rfl⟩
  have hh : Stable (form ℝ k) (pull B⁻¹ V) :=
    stable_of_axes (h.axes hb hA hs ht) (hs.image _) (mem_image_of_mem _ hv)
  have hm : cross (x ᵥ* B) (y ᵥ* B) ∈ pull B⁻¹ V := by
    change push B⁻¹ (cross (x ᵥ* B) (y ᵥ* B)) ∈ V
    rwa [← push_cross,push_inverse hb]
  have he := hh.zero (form_isUnit ℝ hk) (transpose_form _ _) (hthin.pull hi) hm
  rw [← push_cross] at he
  rw [← push_inverse hb (cross x y),he,map_zero]

end PMix.Wedge
