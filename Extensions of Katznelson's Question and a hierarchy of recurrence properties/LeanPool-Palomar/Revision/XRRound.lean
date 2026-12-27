module
public import Katznelson.FreeGenerator

/-! Remark 6.3. On a positive-dimensional torus the rounded vector cannot serve
as the generator in Lemma 5.1, even if it is very close to a generator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Finset
open Set Filter Topology Function
open TopologicalSpace

open NilBohr.Alweiss

theorem remark6_3 {N P : ℕ} (hN : 0 < N) (hP : 0 < P)
    {b : NilBohr.Alweiss.Torus N} (hb : P • b = 0) : ¬ Generator b := by
  intro hg
  have hfree := hg.free.mul hP
  rw [hb] at hfree
  have h := hfree (fun _ => (1:ℤ)) (by simp [rowValue])
  have : (1:ℤ) = 0 := congrFun h ⟨0,hN⟩
  exact one_ne_zero this

end Katznelson.Flag
end
