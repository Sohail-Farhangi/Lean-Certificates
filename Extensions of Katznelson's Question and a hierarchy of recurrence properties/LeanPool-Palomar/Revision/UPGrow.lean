module
public import Revision.UPOpen
public import Revision.UBox

/-! One simultaneous derivative return adds the next translate to the marked set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace PET
variable {A : Register}
variable {K : Type} [TopologicalSpace K] {Y : Set (Array A K)}
    {p : Ultra} {W : Set ℤ} {F : Set A.Row} {v : A.Row}


theorem enlarge (hp : baseF p ≤ around) (hi : p+p=p) (hm : Minimal Y)
    (hf : F.Finite) (hv : ∀ D : Set ℤ, D.Finite → Win Y p (derived F D v))
    {U B : Set (Array A K)} (ho : IsOpen U) (hw : W ∈ baseF p)
    {D : Set ℤ} (hb : IsOpen B) (hd : D.Finite) (hg : ∀ d ∈ D, GoodSum A p W d)
    {I : Finset A.Row}
    (ht : ∀ a ∈ I, ∃ d ∈ D, ∀ x ∈ Y ∩ B, ∀ r ∈ F, r ≠ 0 →
      shift A a (shift A (diff d r) x) ∈ U)
    (b : A.Row) (hn : (Y ∩ (B ∩ shift A b ⁻¹' U)).Nonempty)
    [DecidableEq A.Row] : All Y U p W F (insert b I) := by
  have h := schedule hp hi hw hd hg
  obtain ⟨s,hs,V,ho',⟨x,hx,hx'⟩,hk⟩ := win_open (hv _ (hd.insert 0))
    (df_finite hf (hd.insert 0) v) (hb.inter (ho.preimage (shift_cont A b))) hn
    (eventually_iff.mp h)
  let C := shift A (diff s v) ⁻¹' V
  have step (d : ℤ) (hd' : d ∈ insert 0 D) (z : Array A K) (hz : z ∈ Y ∩ C)
      (r : A.Row) (hr : r ∈ F) (hr' : r ≠ 0) :
      shift A (diff s (A.move d r-v) + diff s v) z ∈ Y ∩ (B ∩ shift A b ⁻¹' U) :=
    by
      refine ⟨hm.steady _ _ hz.1,?_⟩
      have hv' := hk _ hz.2 _ ⟨r,hr,hr',d,hd',rfl⟩
      rw [shifts] at hv'
      exact hv'
  refine ⟨C,(· + s) '' (insert 0 D),ho'.preimage (shift_cont A _),
    ⟨shift A (-(diff s v)) x,hm.steady _ _ hx,?_⟩,(hd.insert 0).image _,?_,?_⟩
  · change shift A (diff s v) (shift A (-(diff s v)) x) ∈ V
    rwa [unshift]
  · rintro _ ⟨d,h',rfl⟩
    exact (hs d h').1
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · refine ⟨0+s,⟨0,Or.inl rfl,rfl⟩,fun z hz r hr hne => ?_⟩
    rw [chain (hs 0 (Or.inl rfl)).2 r v]
    simpa only [diff,at_origin,sub_self,zero_add,Set.mem_preimage] using (step 0 (Or.inl rfl) z hz r hr hne).2.2
  obtain ⟨d,h',he⟩ := ht a ha
  refine ⟨d+s,⟨d,Or.inr h',rfl⟩,?_⟩
  intro z hz r hr hne
  rw [chain (hs d (Or.inr h')).2 r v,add_assoc,← shifts]
  have h' := step d (Or.inr h') z hz r hr hne
  exact he _ ⟨h'.1,h'.2.1⟩ r hr hne


theorem of_derivative (hp : baseF p ≤ around) (hi : p+p=p) (hm : Minimal Y)
    (hf : F.Finite) (hv : ∀ D : Set ℤ, D.Finite → Win Y p (derived F D v)) :
    Win Y p F := by
  classical
  intro U ho hn W hw
  obtain ⟨L,hL⟩ := hm.covers U ho hn
  let M := L.powerset.filter (All Y U p W F)
  have he : ∅ ∈ M :=
    mem_filter.mpr ⟨mem_powerset.mpr (Finset.empty_subset L),
      U,∅,ho,hn,Set.finite_empty,by simp,by simp⟩
  obtain ⟨I,hI,hmax⟩ := Finset.exists_max_image M Finset.card ⟨_,he⟩
  obtain ⟨hil,B,D,hb,⟨x,hx,hx'⟩,hd,hg,ht⟩ := mem_filter.mp hI
  obtain ⟨b,hbl,hb'⟩ := hL x hx
  have hbi : b ∈ I := by
    by_contra hne
    have he' : insert b I ∈ M := mem_filter.mpr
      ⟨mem_powerset.mpr (Finset.insert_subset hbl (mem_powerset.mp hil)),
        enlarge hp hi hm hf hv ho hw hb hd hg ht b ⟨x,hx,hx',hb'⟩⟩
    have hle := hmax _ he'
    rw [card_insert_of_notMem hne] at hle
    exact Nat.not_succ_le_self _ hle
  obtain ⟨d,hd',hh⟩ := ht _ hbi
  refine ⟨d,(hg _ hd').1.1,_,⟨hm.steady b x hx,hb'⟩,fun r hr hne => ?_⟩
  rw [shifts,add_comm,← shifts]
  exact hh x ⟨hx,hx'⟩ r hr hne

theorem win (hp : baseF p ≤ around) (hi : p+p=p) (hm : Minimal Y)
    (hf : F.Finite) : Win Y p F := by
  classical
  let P : Multiset ℕ → Prop := fun ns =>
    ∀ M : Multiset (Tag A), degrees M = ns → Valid M →
      ∀ F : Set A.Row, F.Finite → Covered M F → Win Y p F
  have hh : ∀ ns, P ns := by
    intro n₀
    refine Multiset.wellFounded_isDershowitzMannaLT.induction (C := P) n₀ ?_
    intro ns ih M he hv Q hq hc
    subst ns
    by_cases hn : M = 0
    · subst M
      intro U _ hu W hw
      obtain ⟨x,hx⟩ := hu
      obtain ⟨s,hs⟩ := (eventually_mem_set.mpr hw).exists
      refine ⟨s,hs,x,hx,fun r hr hne => ?_⟩
      obtain ⟨u,hu',_⟩ := (hc r hr).resolve_left hne
      simp at hu'
    obtain ⟨v,N,rfl,hmin⟩ := minimum hn
    apply of_derivative (v:=v.2) hp hi hm hq
    intro D hd
    obtain ⟨M',hv',hc',hh'⟩ := down hv hmin hc hq hd
    exact ih _ hh' M' rfl hv' _ (df_finite hq hd _) hc'
  obtain ⟨M,hv,hc,_⟩ := flex hf (Finset.univ.sup A.wt + 1)
    (fun _ _ i _ hi' => False.elim ((Nat.not_succ_le_self _)
      (hi'.trans (Finset.le_sup (f:=A.wt) (Finset.mem_univ i)))))
  exact hh (degrees M) M rfl hv F hf hc

variable {E : Set (Array A K)}

theorem hits (hp : baseF p ≤ around) (hi : p+p=p) (hm : Minimal Y)
    (he : Y ⊆ E) : Y ⊆ turn A p E := by
  intro x hx U hu
  obtain ⟨F,V,hf,hv,h⟩ := box hu
  let B := ⋂ r ∈ F, (fun y : Array A K => y r) ⁻¹' interior (V r)
  have hb : IsOpen B := hf.isOpen_biInter fun i _ =>
    isOpen_interior.preimage (continuous_apply _)
  have hxb : x ∈ B := Set.mem_iInter₂.mpr fun r _ =>
    mem_interior_iff_mem_nhds.mpr (hv r)
  by_contra hno
  push Not at hno
  obtain ⟨s,hs,z,⟨hz,hz'⟩,hk⟩ := win hp hi hm hf B hb ⟨_,hx,hxb⟩ _ (eventually_iff.mp hno)
  apply hs _ ⟨z,he hz,rfl⟩
  apply h
  intro r hr
  have ha : shift A (diff s r) z ∈ B := by
    by_cases he' : r = 0
    · subst r; simpa [diff] using hz'
    exact hk r hr he'
  have hv' : shift A (diff s r) z r ∈ V r :=
    interior_subset (Set.mem_iInter₂.mp ha r hr)
  change z (r + (A.move s r - r)) ∈ V r at hv'
  rw [add_comm,sub_add_cancel] at hv'
  exact hv'

end PET

end RegisterAction

end Katznelson.Lifting
end
