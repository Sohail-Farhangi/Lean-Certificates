module
public import Revision.UCAff
public import Revision.UCAuto

/-! Eliminate any finite number of coordinates additive on the current tail. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Congruences
variable {A : Register} {P : Auto A → Prop}

theorem combine {Q : Auto A → Prop} (hp : Torsor P) (hq : Torsor Q) :
    Torsor (fun f => P f ∧ Q f) :=
  fun _ _ _ hf hg hh =>
    ⟨hp _ _ _ hf.1 hg.1 hh.1,hq _ _ _ hf.2 hg.2 hh.2⟩

theorem fixed_torsor (A : Register) (k : ℕ) :
    Torsor (A:=A) (fun f => Fixed f k) := by
  intro f g h hf hg hh r hr
  change h (g.symm (f r)) = r
  rw [hf _ hr,show g.symm r = r from g.symm_apply_eq.mpr (hg r hr).symm,hh _ hr]

def δ (f : Auto A) (r : A.Row) := f r - r

theorem increment {k : ℕ} {f g h : Auto A} (tf : Tri f) (tg : Tri g)
    (hg : Fixed g k) (hh : Fixed h k) {r : A.Row} (hr : A.Below (k+1) r) :
    δ (triad f g h) r = δ f r - δ g r + δ h r := by
  let z := δ f r - δ g r
  have hz : A.Below k z := PET.minus (tf _ _ hr) (tg _ _ hr)
  have he : g.symm (f r) = z+r := by
    apply g.symm_apply_eq.mpr
    rw [map_add,hg _ hz]
    unfold z δ
    abel
  change h (g.symm (f r)) - r = _
  rw [he,map_add,hh _ hz]
  exact (add_sub_assoc _ _ _)

theorem impose {J : Type} (hp : Torsor P) (ha : Approx P) (u : J → Auto A → ℤ)
    (hl : ∀ i f g h, P f → P g → P h →
      u i (triad f g h) = u i f - u i g + u i h)
    (hd : ∀ i f (n m : ℕ), Same f (n*m) → (m:ℤ) ∣ u i f)
    (S : Finset J) : Approx (fun f => P f ∧ ∀ j ∈ S, u j f = 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ha
  | @insert i S _ ih =>
    intro n hn
    let Q (a : ℤ) := ∃ f, (P f ∧ ∀ j ∈ S, u j f = 0) ∧ Same f n ∧ u i f = a
    have hq : Q 0 := by
      apply affine (P:=Q)
      · rintro _ _ _ ⟨f,⟨pf,hf⟩,sf,rfl⟩ ⟨g,⟨pg,hg⟩,sg,rfl⟩ ⟨h,⟨ph,hh⟩,sh,rfl⟩
        refine ⟨triad f g h,⟨hp _ _ _ pf pg ph,fun j hj => ?_⟩,
          Same.torsor A n _ _ _ sf sg sh,hl i _ _ _ pf pg ph⟩
        rw [hl j _ _ _ pf pg ph,hf _ hj,hg _ hj,hh _ hj,sub_zero,add_zero]
      intro m hm
      obtain ⟨f,hf,hs⟩ := ih (n*m) (Nat.mul_pos hn hm)
      exact ⟨_,⟨f,hf,hs.weaken,rfl⟩,hd i _ n m hs⟩
    obtain ⟨f,⟨pf,hf⟩,sf,he⟩ := hq
    exact ⟨f,⟨pf,by rw [Finset.forall_mem_insert]; exact ⟨he,hf⟩⟩,sf⟩


end Congruences

end RegisterAction

end Katznelson.Lifting
end
