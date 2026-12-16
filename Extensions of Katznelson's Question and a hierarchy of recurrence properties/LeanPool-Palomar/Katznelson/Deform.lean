module
public import Katznelson.Defs

/-! Elementary homotopies with a constraint on the fibers of a map.
The parameter ranges over the whole real line; the endpoints used
are 0 and 1. This convention avoids subtype arithmetic when splicing. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Deform (r : X → X → Prop) (f g : X → Y) : Prop :=
  ∃ H : ℝ → X → Y, Continuous (Function.uncurry H) ∧
    (∀ x, H 0 x = f x) ∧ (∀ x, H 1 x = g x) ∧
    ∀ t x y, r x y → H t x = H t y

namespace Deform
variable {r : X → X → Prop} {f g h : X → Y}

theorem refl (hf : Continuous f) (he : ∀ x y, r x y → f x = f y) : Deform r f f :=
  ⟨fun _ => f,hf.comp continuous_snd,fun _ => rfl,fun _ => rfl,fun _ => he⟩

theorem left (h : Deform r f g) : Continuous f := by
  obtain ⟨H,hc,h₀,_⟩ := h
  rw [← funext h₀]
  exact hc.comp (continuous_const.prodMk continuous_id)

theorem symm (hf : Deform r f g) : Deform r g f := by
  obtain ⟨H,hc,h₀,h₁,he⟩ := hf
  refine ⟨fun t x => H (1-t) x, hc.comp (((continuous_const (y := (1:ℝ))).sub continuous_fst).prodMk
    continuous_snd),?_,?_,fun _ => he _⟩
  · simpa using h₁
  · simpa using h₀

theorem trans (hf : Deform r f g) (hg : Deform r g h) : Deform r f h := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  obtain ⟨G,hG,g₀,g₁,eG⟩ := hg
  refine ⟨fun t x => if 2*t ≤ 1 then F (2*t) x else G (2*t-1) x,?_,
    by simpa using h₀,by norm_num; exact g₁,?_⟩
  · have h2 : Continuous (fun x : ℝ × X => 2*x.1) := continuous_const.mul continuous_fst
    exact (hF.comp (h2.prodMk continuous_snd)).if_le
      (hG.comp ((h2.sub continuous_const).prodMk continuous_snd)) h2 continuous_const
      (fun x hx => by
        change F (2*x.1) x.2 = G (2*x.1-1) x.2
        rw [hx,sub_self,h₁,g₀])
  · intro t x y hxy
    simp only [eF _ _ _ hxy,eG _ _ _ hxy]

variable [Group Y] [IsTopologicalGroup Y]

theorem mul {k : X → Y} (hf : Deform r f g) (hh : Deform r h k) :
    Deform r (fun x => f x * h x) (fun x => g x * k x) := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  obtain ⟨G,hG,g₀,g₁,eG⟩ := hh
  exact ⟨fun t x => F t x * G t x,hF.mul hG,fun x => by simp only [h₀,g₀],fun x => by simp only [h₁,g₁],
    fun t x y he => by simp only [eF t x y he,eG t x y he]⟩

theorem inv (hf : Deform r f g) :
    Deform r (fun x => (f x)⁻¹) (fun x => (g x)⁻¹) := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  exact ⟨fun t x => (F t x)⁻¹,hF.inv,fun x => by simp only [h₀],fun x => by simp only [h₁],
    fun t x y he => by simp only [eF t x y he]⟩

theorem pow (hf : Deform r f g) (n : ℕ) :
    Deform r (fun x => (f x)^n) (fun x => (g x)^n) := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  exact ⟨fun t x => (F t x)^n,hF.pow n,fun x => by simp only [h₀],fun x => by simp only [h₁],
    fun t x y he => by simp only [eF t x y he]⟩

end Deform
end Katznelson.Sphere
end
