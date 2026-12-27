module
public import Revision.USMatch
public import Revision.USDesc

/-! The row lattice as a quotient of a free commutative monoid. Lexicographic order is independent of the partial order used for Dickson's lemma. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
    {H V : Subgroup (Array A K)}

abbrev Index (A : Register) := A.I × A.I × Bool
abbrev Word (A : Register) := Index A → ℕ

def slots (A : Register) (d : Lex (Word A)) : A.Row :=
  fun i j => (ofLex d (i,j,true) : ℤ) - ofLex d (i,j,false)

theorem slots_onto (A : Register) : Surjective (slots A) := by
  intro r
  refine ⟨toLex fun z => if z.2.2 then (r z.1 z.2.1).toNat else
    (- r z.1 z.2.1).toNat,?_⟩
  ext i j
  simp [slots]

theorem slots_add (x y : Lex (Word A)) :
    slots A (x+y) = slots A x + slots A y := by
  ext i j
  change ((ofLex x (i,j,true) + ofLex y (i,j,true) : ℕ) : ℤ) -
    ((ofLex x (i,j,false) + ofLex y (i,j,false) : ℕ) : ℤ) = _
  simp [slots]
  omega

section
variable [LinearOrder (Index A)]

theorem lex_wf (A : Register) [LinearOrder (Index A)] : WellFoundedLT (Lex (Word A)) := by
  let _ : WellQuasiOrderedLE (Lex (Word A)) :=
    Monotone.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective
      Pi.toLex_monotone toLex.surjective
  infer_instance

abbrev past (d : Word A) := prior (slots A) (toLex d)

theorem translated {a b : Word A} (h : a ≤ b) :
    ∃ w : A.Row, slots A (toLex a) + w = slots A (toLex b) ∧
      ∀ j ∈ past a, j+w ∈ past b := by
  let u := toLex (b-a)
  have e : toLex a + u = toLex b := congrArg toLex (show a + (b-a) = b from funext fun i => Nat.add_sub_of_le (h i))
  refine ⟨slots A u,(slots_add _ _).symm.trans (congrArg (slots A) e),?_⟩
  rintro _ ⟨d,hd,rfl⟩
  exact ⟨d+u,show d+u < toLex b from (add_lt_add_left
    (show d < toLex a from hd) u).trans_eq e,slots_add _ _⟩

omit [TopologicalSpace K] in
theorem residual_anti (hh : Steady A (H : Set (Array A K)))
    (hv : Steady A (V : Set (Array A K))) :
    Antitone (fun a : Word A => residual (past a) (slots A (toLex a)) H V) := by
  intro a b hab
  obtain ⟨w,he,h'⟩ := translated hab
  rintro k ⟨x,hx,⟨y,hy,hy',hxy⟩,rfl⟩
  exact ⟨_,hv w _ hx,⟨_,hh w _ hy,by simpa only [shift,he] using hy',
    fun j hj => hxy _ (h' j hj)⟩,congrArg x he⟩

end



variable {I : Type} [CompactSpace K] [T2Space K]

theorem direct_test (hK : NormalNSS K) {H : Subgroup (I → K)}
    (hc : IsClosed (H : Set (I → K))) (hh : Diagonal H) (F : Set I) (i : I) :
    ∃ W : Set (I → K), IsOpen W ∧ (H : Set (I → K)) ⊆ W ∧
      ∀ V : Subgroup (I → K), (V : Set (I → K)) ⊆ W →
        residual F i H V ≤ lastGroup F i H := by
  obtain ⟨U,hu,hn,hl⟩ := hK _ (last_closed F i hc) (normal_last F i hh)
  refine ⟨{x : I → K | obey F i H x}ᶜ ∪ (fun x => x i) ⁻¹' U,
    (obey_closed F i hc).isOpen_compl.union (hu.preimage (continuous_apply i)),?_,?_⟩
  · intro x hx
    by_cases hx' : obey F i H x
    · exact Or.inr (hn ⟨x,hx,hx',rfl⟩)
    exact Or.inl hx'
  intro V hs
  apply hl
  rintro _ ⟨z,hz,hz',rfl⟩
  exact (hs hz).resolve_left (fun nh => nh hz')



theorem rigid (hK : NormalNSS K) (hc : IsClosed (H : Set (Array A K)))
    (hh : Diagonal H) (ht : Steady A (H : Set (Array A K))) :
    ∃ W : Set (Array A K), IsOpen W ∧ (H : Set (Array A K)) ⊆ W ∧
      ∀ V : Subgroup (Array A K), Diagonal V → Steady A (V : Set (Array A K)) →
        (V : Set (Array A K)) ⊆ W → V ≤ H := by
  let _ : LinearOrder (Index A) := LinearOrder.lift' (Fintype.equivFin (Index A)) (Fintype.equivFin (Index A)).injective
  let _ := lex_wf A
  let N := fun a : Word A => lastGroup (past a) (slots A (toLex a)) H
  obtain ⟨S,hS⟩ := tests hK (N:=N) (fun _ => last_closed _ _ hc)
    (fun _ => normal_last _ _ hh) (residual_anti ht ht)
  choose W ho hw he using fun a : Word A =>
    direct_test hK hc hh (past a) (slots A (toLex a))
  refine ⟨⋂ a ∈ S, W a,isOpen_biInter_finset (fun a _ => ho a),
    fun _ hx => Set.mem_iInter₂.mpr (fun a _ => hw a hx),?_⟩
  intro V hv hs hV
  apply matched (slots A) (slots_onto A) hc hh hv
  intro b
  obtain ⟨a,ha,hab,han⟩ := hS (ofLex b)
  exact ((residual_anti ht hs hab).trans
    (he a V (fun x hx => Set.mem_iInter₂.mp (hV hx) a ha))).trans han


theorem stabilize (hK : NormalNSS K) (L : ℕ → Subgroup (Array A K))
    (hc : ∀ i, IsClosed (L i : Set (Array A K))) (hd : ∀ i, Diagonal (L i))
    (ht : ∀ i, Steady A (L i : Set (Array A K))) (hm : Antitone L) :
    ∃ n, L n ≤ L (n+1) := by
  let H := ⨅ i, L i
  have he : (H : Set (Array A K)) = ⋂ i, (L i : Set (Array A K)) := by ext; simp [H]
  have hh : IsClosed (H : Set (Array A K)) := he.symm ▸ isClosed_iInter hc
  have hdiag : Diagonal H := fun k => Subgroup.mem_iInf.mpr fun i => hd i k
  have hs : Steady A (H : Set (Array A K)) :=
    fun a x hx => Subgroup.mem_iInf.mpr (fun i => ht i a _ (Subgroup.mem_iInf.mp hx i))
  obtain ⟨W,ho,hw,hh'⟩ := rigid hK hh hdiag hs
  obtain ⟨n,hn⟩ := trap hc (fun _ _ h => hm h) ho (he ▸ hw)
  exact ⟨n,(hh' _ (hd n) (ht n) hn).trans (iInf_le L _)⟩


end Stability

end RegisterAction

end Katznelson.Lifting
end
