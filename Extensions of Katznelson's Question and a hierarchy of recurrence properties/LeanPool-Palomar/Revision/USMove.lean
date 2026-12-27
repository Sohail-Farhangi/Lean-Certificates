module
public import Revision.USPack
public import Revision.UCFlag
public import Revision.UCMod

/-! Two-sided eventual containments, transporters, and congruence closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
  (P Q : Pack A K) {f g h : A.Row ≃+ A.Row}

def Carries (f : A.Row ≃+ A.Row) := ∀ x : Array A K, x ∈ P.H ↔ x ∘ f ∈ Q.H

theorem carry_of (he : (P.pre f).H = Q.H) : Carries P Q f := by
  intro x
  rw [← he,Pack.pre_mem]
  simp [Function.comp_def]

theorem carry_trans {S : Pack A K} (u : Carries P Q f) (v : Carries Q S g) :
    Carries P S (g.trans f) := fun x => (u x).trans (v _)

theorem carry_inv (u : Carries P Q f) : Carries Q P f.symm := by
  intro x
  simpa [Function.comp_def] using (u (x ∘ f.symm)).symm

theorem carriers : Congruences.Torsor (Carries P Q) := by
  intro f g h hf hg hh x
  exact (hh x).trans (((carry_inv P Q hg) _).trans (hf _))

variable [CompactSpace K] [T2Space K]
theorem equal_pair (hK : NormalNSS K)
    (he : (P.pre f).H ≤ Q.H) (he' : (Q.pre g).H ≤ P.H) :
    (P.pre f).H = Q.H := by
  have eq : (P.pre (g.trans f)).H = ((P.pre f).pre g).H := rfl
  have hle := (((P.pre f).pre_le Q g).mpr he).trans he'
  rw [← eq] at hle
  have hh := P.onto hK _ hle
  rw [eq] at hh
  exact le_antisymm he ((Q.pre_le (P.pre f) g).mp (he'.trans hh))


theorem eventual_sub (hK : NormalNSS K) {p : Ultra}
    (he : turn A p (P.H : Set (Array A K)) = (Q.H : Set (Array A K))) :
    ∀ᶠ t in baseF p, (P.pre (A.changeRows t)).H ≤ Q.H := by
  obtain ⟨W,ho,hw,hs⟩ := rigid hK Q.closed Q.diag Q.steady
  have hn : ∀ x ∈ Wᶜ, x ∉ turn A p (P.H : Set (Array A K)) := by
    rw [he]
    exact fun _ hx he' => hx (hw he')
  filter_upwards [tight (p:=p) (A:=fun t => twist A t '' (P.H : Set (Array A K))) ho.isClosed_compl.isCompact hn] with t ht
  refine hs _ (P.pre (A.changeRows t)).diag (P.pre (A.changeRows t)).steady ?_
  rw [Pack.pre_image]
  intro x hx
  by_contra h
  exact ht x h hx

set_option maxHeartbeats 350000 in
theorem fixed (hK : NormalNSS K) {p q : Ultra} (hp : baseF p ≤ around)
    (he : turn A p (P.H : Set (Array A K)) = (Q.H : Set (Array A K)))
    (hf : turn A q (Q.H : Set (Array A K)) = (P.H : Set (Array A K))) :
    P.H = Q.H ∧ ∀ᶠ t in baseF p, Carries P P (A.changeRows t) := by
  obtain ⟨s,hs⟩ := (eventual_sub Q P hK hf).exists
  have hc : ∀ᶠ t in baseF p, Carries P Q (A.changeRows t) :=
    (eventual_sub P Q hK he).mono fun _ ht => carry_of P Q (equal_pair P Q hK ht hs)
  have ha : Congruences.Approx (fun f => Carries P Q f ∧ Congruences.Tri f) := by
    intro n hn
    obtain ⟨t,ht,hm⟩ := (hc.and ((Congruences.row_mod A hn).filter_mono hp)).exists
    exact ⟨A.changeRows t,⟨ht,fun _ _ h => A.drop t h⟩,hm⟩
  have hi := Congruences.identity (Congruences.combine (carriers P Q)
    (Congruences.Tri.torsor A)) ha (fun _ h => h.2)
  have hh : P.H = Q.H := Subgroup.ext fun x => hi.1 x
  exact ⟨hh,hc.mono fun _ he' x => (he' x).trans (by rw [hh])⟩


end Stability

end RegisterAction

end Katznelson.Lifting
end
