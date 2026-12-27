module
public import Revision.ULSpace

/-! On a finite orbit of cosets the congruence argument forces trivial action. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
    (P : Pack A K)

def Rel (x y : Array A K) := x*y⁻¹ ∈ P.H

theorem refl (x : Array A K) : Rel P x x := by simp [Rel]

variable {P} {x y z : Array A K}

theorem Rel.symm (h : Rel P x y) : Rel P y x := by
  simpa only [Rel,mul_inv_rev,inv_inv] using P.H.inv_mem (show x*y⁻¹ ∈ P.H from h)

theorem Rel.trans (h : Rel P x y) (h' : Rel P y z) : Rel P x z := by
  simpa only [Rel,mul_assoc,inv_mul_cancel_left] using
    (P.H.mul_mem (show x*y⁻¹ ∈ P.H from h) (show y*z⁻¹ ∈ P.H from h'))

theorem Rel.shifted (h : Rel P x y) {f : Congruences.Auto A} (hf : Carries P P f) :
    Rel P (x ∘ f) (y ∘ f) := (hf (x*y⁻¹)).mp h

theorem rel_torsor (P : Pack A K) (x y : Array A K) :
    Congruences.Torsor (fun f => Carries P P f ∧ Rel P (x ∘ f) y) := by
  intro f g h hf hg hh
  refine ⟨carriers P P f g h hf.1 hg.1 hh.1,?_⟩
  have he := ((hh.2.trans hg.2.symm).shifted (carry_inv P P hg.1)).shifted hf.1
  have he' : ((x ∘ g) ∘ g.symm) ∘ f = x ∘ f := by ext1; simp
  rw [he'] at he
  exact he.trans hf.2

theorem only_class {p : Ultra} (hp : baseF p ≤ around)
    (ht : ∀ᶠ t in baseF p, Carries P P (A.changeRows t))
    (h : ∀ᶠ t in baseF p, Rel P (twist A t x) y) : Rel P x y := by
  apply (Congruences.identity (Congruences.combine (rel_torsor P x y)
    (Congruences.Tri.torsor A)) ?_ (fun _ h => h.2)).1.2
  intro n hn
  obtain ⟨t,⟨ht',hy⟩,hm⟩ := ((ht.and h).and ((Congruences.row_mod A hn).filter_mono hp)).exists
  exact ⟨A.changeRows t,⟨⟨ht',hy⟩,fun _ _ h' => A.drop t h'⟩,hm⟩

theorem finite_orbit {p : Ultra} (hp : baseF p ≤ around)
    (ht : ∀ᶠ t in baseF p, Carries P P (A.changeRows t))
    {S : Set (Array A K)} (hs : S.Finite)
    (h : ∀ᶠ t in baseF p, ∃ y ∈ S, Rel P (twist A t x) y) :
    ∀ᶠ t in baseF p, Rel P (twist A t x) x := by
  have he : ∃ y ∈ S, ∀ᶠ t in baseF p, Rel P (twist A t x) y := by
    by_contra! no
    obtain ⟨t,⟨y,hy,he⟩,hn⟩ := (h.and ((eventually_all_finite hs).mpr no)).exists
    exact hn _ hy he
  obtain ⟨y,_,hy⟩ := he
  exact hy.mono fun _ h' => h'.trans (only_class hp ht hy).symm


variable (P)
variable [T2Space K] [CompactSpace K] [Finite K]

omit [CompactSpace K] in
theorem finite_nss (K : Type) [TopologicalSpace K] [T2Space K] [Finite K] [Group K] :
    NormalNSS K := by
  intro N _ _
  exact ⟨N,by simp,Set.Subset.rfl,fun _ h => h⟩

theorem finite_fixed {p : Ultra} (hp : baseF p ≤ around)
    (ht : ∀ᶠ t in baseF p, Carries P P (A.changeRows t))
    {x : Array A K} (hx : x ∈ L P) :
    ∀ᶠ t in baseF p, Rel P (twist A t x) x := by
  obtain ⟨F,hf,he⟩ := determining P (finite_nss K)
  let _ : Finite F := hf
  let W : Set (F → K) := Set.range fun z : L P => fun i : F => z.val i.val
  choose r hr using fun w : W => w.property
  have hs : (Set.range fun w : W => (r w).val).Finite := Set.finite_range _
  apply finite_orbit hp ht hs
  filter_upwards [ht] with t h
  let y : L P := ⟨twist A t x,moved P hx h⟩
  let w : W := ⟨fun i => y.val i.val,⟨y,rfl⟩⟩
  exact ⟨_,⟨w,rfl⟩,agree P he y.property (r w).property
    (fun i hi => (congrFun (hr w) ⟨i,hi⟩).symm)⟩


end Stability

end RegisterAction

end Katznelson.Lifting
end
