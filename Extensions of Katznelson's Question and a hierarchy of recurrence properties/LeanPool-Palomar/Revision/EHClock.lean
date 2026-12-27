module
public import Revision.EHNames
public import Revision.EHRefine

/-! Reveal the clock once and then read any product name from all phase sections. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting
variable {Z : Process} {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : Z.Y → A}

variable {m : ℕ} [NeZero m]

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem marginal (m : ℕ) [NeZero m] (f : Z.Y → A) :
    observableEntropy (clock m Z).μ (fun z => f z.1) = observableEntropy Z.μ f := by
  unfold observableEntropy
  congr 1
  funext a
  rw [show (fun z : (clock m Z).Y => f z.1) ⁻¹' {a} = (f ⁻¹' {a}) ×ˢ (Set.univ : Set (ZMod m)) by
    ext z; exact ⟨fun h => ⟨h,trivial⟩,fun h => h.1⟩]
  change (Z.μ.prod (uniform m)).real ((f ⁻¹' {a}) ×ˢ Set.univ) = _
  rw [measureReal_prod_prod]
  simp [measureReal_def]

theorem clock_info {g : (clock m Z).Y → A} (hg : Measurable g) (n : ℕ) :
    let p := fun (x : Z.Y) (j : ZMod m) => g (x,j)
    info (clock m Z) g n ≤ info Z p n + observableEntropy (clock m Z).μ (fun z => z.2) := by
  intro p
  have hp : Measurable p := Measurable.of_eval fun i =>
    hg.comp (measurable_id.prodMk measurable_const)
  have hf := name_meas (Z:=Z) hp n
  unfold info
  rw [← marginal (Z:=Z) m (name Z p n)]
  have h₁ : Measurable (fun z : (clock m Z).Y => name Z p n z.1) := hf.comp measurable_fst
  have h₂ : Measurable (fun z : (clock m Z).Y => z.2) := measurable_snd
  apply le_trans _ (observableEntropy_prod_le _ h₁ h₂)
  apply entropy_le _ (h₁.prodMk h₂)
  intro x y h
  simp only [Prod.mk.injEq] at h
  apply funext
  intro i
  change g (Z.R i.val x.1, ((i.val:ℤ):ZMod m) + x.2) = g (Z.R i.val y.1, ((i.val:ℤ):ZMod m) + y.2)
  rw [h.2]
  exact congrFun (congrFun h.1 i) _

end Katznelson.TailBound
end
