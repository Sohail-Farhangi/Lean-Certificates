module

public import PCoeff.PlantInner

/-! # Uniform separation of a compact set of choices -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}

variable {U : Set (Bundle (Gaps r A J))}


theorem pair_separation (h : U.Finite) {w v : Block r A J n} (hne : w ≠ v) (L : ℝ) :
    ∀ᶠ W : ℝ in atTop, ∀ x ∈ garden C U, ∀ y ∈ garden C U,
      L * exp (-2*W) < dist (widthMap w x) (widthMap v y) := by
  have hc := garden_compact C h
  have hs : garden C U ⊆ simplex k := fun _ hx ↦ (garden_inner C U hx).2
  have hx := hc.image_of_continuousOn ((C.loop w).project_cont.mono hs)
  have hy := hc.image_of_continuousOn ((C.loop v).project_cont.mono hs)
  have hn : (garden C U).Nonempty := ⟨_,Set.mem_insert _ _⟩
  obtain ⟨⟨z,t⟩,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,hm⟩ :=
    (hx.prod hy).exists_isMinOn ((hn.image _).prod (hn.image _)) continuous_dist.continuousOn
  have hd : 0 < dist (widthMap w x) (widthMap v y) := by
    apply dist_pos.mpr
    intro he
    have hw := (width_apply C w (garden_inner C U hx)).2
    rw [he] at hw
    exact Set.disjoint_left.mp (C.disjoint n hne) hw (width_apply C v (garden_inner C U hy)).2
  have hl : Tendsto (fun W : ℝ ↦ L * exp (-2*W)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id_eq] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))).const_mul L
  filter_upwards [hl.eventually (gt_mem_nhds hd)] with W hW a ha b hb
  exact hW.trans_le (hm (show (widthMap w a, widthMap v b) ∈ _ from
    ⟨⟨_,ha,rfl⟩,⟨_,hb,rfl⟩⟩))

end Return

end PMix.Fixed
