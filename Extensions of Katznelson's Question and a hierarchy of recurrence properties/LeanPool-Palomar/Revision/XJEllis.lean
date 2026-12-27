module
public import Revision.XJSeparate

/-! A compact group acting separately continuously on a compact Hausdorff space acts jointly continuously. We use only separate continuity on the acting group. -/
@[expose] public section
noncomputable section
namespace Katznelson.JointContinuity
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X]
    [CompactSpace H] [CompactSpace X] [T2Space X]
    [Group H] [SeparatelyContinuousMul H]
    {R : H → X → X}

theorem repel (hR : ∀ s, Continuous (R s)) (hR' : ∀ x, Continuous fun s => R s x)
    (h₁ : ∀ x, R 1 x = x) (hm : ∀ s t x, R (s*t) x = R s (R t x))
    {x y : X} (hne : x ≠ y) :
    ∃ V : Set (H × X × X), IsOpen V ∧ (1,x,y) ∈ V ∧
      ∀ p ∈ V, R p.1 p.2.1 ≠ p.2.2 := by
  obtain ⟨f,hx,hy,_⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x:=x)) (isClosed_singleton (x:=y)) (by simpa using hne)
  let F (s : H) (z : X) := 2 * f (R s z)
  obtain ⟨s,V,hV,h₀,h⟩ := near (F:=F) (x:=x) (y:=y)
    (fun s => continuous_const.mul (f.continuous.comp (hR s)))
    (fun z => continuous_const.mul (f.continuous.comp (hR' z)))
    (by have ha : f x = 0 := hx (Set.mem_singleton _)
        have hb : f y = 1 := hy (Set.mem_singleton _)
        norm_num [F,h₁,ha,hb])
  refine ⟨V,hV,h₀,fun p hp he => h p hp ?_⟩
  simp only [F,hm,he]

theorem ellis (hR : ∀ s, Continuous (R s)) (hR' : ∀ x, Continuous fun s => R s x)
    (h₁ : ∀ x, R 1 x = x) (hm : ∀ s t x, R (s*t) x = R s (R t x)) :
    Continuous fun p : H × X => R p.1 p.2 := by
  apply continuous_of_isClosed_graph
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨⟨g,x⟩,y⟩ hn
  have hx : R g x ≠ y := by simpa using hn
  have he : x ≠ R g⁻¹ y := by
    intro h
    apply hx
    rw [h,← hm,mul_inv_cancel,h₁]
  obtain ⟨V,ho,hv,h⟩ := repel hR hR' h₁ hm he
  let F (a : (H × X) × X) := (g⁻¹*a.1.1,a.1.2,R g⁻¹ a.2)
  have hc : Continuous F := ((continuous_const_mul _).comp (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_snd.comp continuous_fst).prodMk ((hR _).comp continuous_snd))
  have h₀ : ((g,x),y) ∈ F ⁻¹' V := by simpa [F] using hv
  apply mem_of_superset ((ho.preimage hc).mem_nhds h₀)
  rintro ⟨⟨g',x'⟩,y'⟩ hh
  simp only [Set.mem_compl_iff,Function.mem_graph]
  intro he'
  apply h _ hh
  change R (g⁻¹*g') x' = R g⁻¹ y'
  rw [hm]
  exact congrArg (R g⁻¹) he'


end Katznelson.JointContinuity
end
