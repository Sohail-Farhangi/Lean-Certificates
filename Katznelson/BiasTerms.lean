module
public import Katznelson.BiasVanish

/-! A word with no singleton uses at most k indices. An overcount by first choosing a table of k indices suffices here. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [DecidableEq I] {k : ℕ}

theorem repeated {u : Slots k → I} (h : ∀ j, ¬ Alone u j) :
    (univ.image u).card ≤ k := by
  have hle (x : I) (hx : x ∈ univ.image u) :
      2 ≤ (univ.filter (fun t => u t = x)).card := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi⟩ := not_forall.mp (h j)
    obtain ⟨he,hn⟩ := not_imp.mp hi
    exact one_lt_card.mpr ⟨i,by simp [he],j,by simp,hn⟩
  have ht := sum_le_sum hle
  rw [← card_eq_sum_card_image,sum_const,smul_eq_mul,card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] at ht
  omega

variable [Fintype I] [Nonempty I]

theorem few (A : Finset (Slots k → I)) (h : ∀ u ∈ A, ∀ j, ¬Alone u j) :
    A.card ≤ (Fintype.card I)^k * k^(2*k) := by
  let pack (v : (Fin k → I) × (Slots k → Fin k)) := v.1 ∘ v.2
  have hh : A.card ≤ (univ : Finset ((Fin k → I) × (Slots k → Fin k))).card := by
    apply card_le_card_of_surjOn pack
    intro u hu
    let S := univ.image u
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin k) by simpa only [Fintype.card_coe,Fintype.card_fin,S] using repeated (h u hu))
    let w (i : Slots k) : S := ⟨u i,mem_image_of_mem _ (mem_univ i)⟩
    let v := Function.extend e (fun x : S => x.val) (fun _ => Classical.arbitrary I)
    refine ⟨(v,e ∘ w),mem_univ _,?_⟩
    funext i
    exact e.injective.extend_apply (fun x : S => x.val) (fun _ => Classical.arbitrary I) (w i)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Slots] using hh

end Katznelson.Channels
end
