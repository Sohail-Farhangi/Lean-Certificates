module

public import PCoeff.MixedImage
public import PCoeff.GroupingSign

/-! # Passing the expansion and sign tests through a finite coding -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}


variable {M : η → Square k}

omit [Fintype ι] [Fintype η] in
theorem recode_map (g : ι → η) (b : ℕ) (w : List ι) :
    recode (fun _ ↦ g) b w = w.map g := by
  induction w generalizing b with
  | nil => rfl
  | cons i l ih => rw [recode,ih,List.map_cons]

omit [Fintype ι] [Fintype η] in
theorem prod_map (g : ι → η) (w : List ι) :
    multiply M (w.map g) = multiply (M ∘ g) w := by
  rw [multiply,multiply,List.map_map]

theorem contract_map (D : Dictionary ι) (g : ι → η)
    (h : Wide (M ∘ g) δ) : Contract (image D.iid (fun _ ↦ g)) M δ := by
  obtain ⟨m,θ,q,hm,hθ,hq,hf⟩ := Mixed.free_step h D
  refine ⟨m,θ,q,hm,hθ,hq,fun x z hx hz j ↦ ?_⟩
  simp only [image_ev,recode_map,prod_map]
  exact hf x z hx hz j

theorem one_sign (D : Dictionary ι) (g : ι → η)
    (h : Active D (M ∘ g) δ) :
    ∃ L : ℕ, 0 < L ∧ ∃ p : ℝ, 0 < p ∧ ∀ (j : ℕ) (v : Row k), v ≠ 0 →
      (image D.iid (fun _ ↦ g)).ev j L (mixed M v) ≤ Real.exp (-p) * flagOf (¬ Signed v) := by
  obtain ⟨L,hL,p,hp,he⟩ := h.one_sign
  refine ⟨L,hL,p,hp,fun j v hv ↦ ?_⟩
  simp only [image_ev,mixed,recode_map,prod_map]
  exact he j v hv

end PMix.Window.Mixed
