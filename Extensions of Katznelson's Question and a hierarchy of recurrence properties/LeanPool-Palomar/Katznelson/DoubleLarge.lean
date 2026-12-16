module
public import Katznelson.DoublePalette
public import NilBohr.Paper

@[expose] public section
noncomputable section
namespace Katznelson.Double
open NilBohr

variable {R : Set ℕ}

theorem syndetic (R : Set ℕ) : NilBohr.Syndetic (distances R) := by
  refine ⟨1,fun a _ => ?_⟩
  by_cases h : a%2 = 0
  · exact ⟨1,le_rfl,Or.inr (show (a+1)%2 ≠ 0 by omega)⟩
  exact ⟨0,by omega,Or.inr h⟩

theorem large (hr : NilBohrRecurrent R) : TwoLarge (distances R) := by
  apply (NilBohr.Paper.theorem_1_7_ii (syndetic R).piecewise).mpr
  intro m hm P ε hε
  obtain ⟨d,hd,hR,hh⟩ := hr m hm (fun i => (P i).dilateInput 2) ε hε
  refine ⟨2*d,by omega,Or.inl ⟨d,hR,rfl⟩,fun i => ?_⟩
  simpa only [SpecialGP.eval_dilateInput,Nat.cast_mul,Nat.cast_ofNat] using hh i

end Katznelson.Double
end
