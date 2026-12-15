module

public import NilBohr.HKMCarry
public import NilBohr.HKMQuotient
public import NilBohr.HKMCharacters
public import NilBohr.HKMVerticalQuotient
public import NilBohr.HKMCompatibility
public import NilBohr.HKMControl
public import NilBohr.HKMPresentation
public import NilBohr.HKMRecognition

/-!
# Finite-order minimal systems are inverse limits of nilsystems

We make the structure groups Lie one at a time, starting at the top.
Each step is a quotient by an arbitrarily small compact group of motions
centralizing time. Compatibility keeps a previously constructed Lie tower
as a factor throughout this procedure.
-/

@[expose] public section
noncomputable section
namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Motions ProLimits NilSystems

/-- The first k structure groups, counting down from the top, are Lie. -/
inductive PartialTower : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X} {d : ℕ}, FiniteOrder T d → ℕ → Prop
  | zero {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      {T : X ≃ₜ X} {d : ℕ} {H : FiniteOrder T d} : PartialTower H 0
  | base {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      {T : X ≃ₜ X} {d : ℕ} {H : FiniteOrder T d}
      {k : ℕ} (h : LieFiber H) (he : d = 1) : PartialTower H (k+1)
  | step {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
      {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} {d m : ℕ}
      {H : FiniteOrder T d} {J : FiniteOrder R m}
      {k : ℕ} (P : TopFactor H R π) (h : LieFiber H) (he : m+1 = d) (t : PartialTower J k) :
        PartialTower H (k+1)


variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
  [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
  {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} {d m k : ℕ} {H : FiniteOrder T d}

theorem PartialTower.tower (h : PartialTower H k) (hk : d ≤ k) : LieTower H := by
  induction h with
  | @zero _ _ _ _ _ _ _ J => exact False.elim ((Nat.not_le.mpr J.pos) hk)
  | base h he => exact .base h he
  | step P h he _ ih => exact .step P h he (ih (by omega))

def Improve (H : FiniteOrder T d) (k : ℕ) : Prop :=
  ∀ W ∈ 𝓝 (1 : Motions H), ∃ B : Subgroup (Motions H), IsCompact (B : Set (Motions H)) ∧
    (B : Set (Motions H)) ⊆ W ∧ (∀ g ∈ B, g * time H = time H * g) ∧
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : MetrizableSpace Z)
      (_ : Nonempty Z) (S : Z ≃ₜ Z) (p : X → Z) (K : FiniteOrder S d), FactorMap T S p ∧
      (∀ x y, p x = p y ↔ ∃ g ∈ B, g x = y) ∧ PartialTower K (k+1)

theorem improve_zero (H : FiniteOrder T d) : Improve H 0 := by
  intro W hw
  let : MetrizableSpace (FiberGroup H) := fiber_metric H
  let c := fun a : FiberGroup H => central H (Multiplicative.ofAdd a)
  have hcont : Continuous c := central_cont H
  have hw' : c ⁻¹' W ∈ 𝓝 (0 : FiberGroup H) := hcont.continuousAt.preimage_mem_nhds
    (show W ∈ 𝓝 (central H 1) by rwa [map_one])
  obtain ⟨ι,_,χ,hc,hχ⟩ := small_characters _ hw' separate_point
  let D : Subgroup (Multiplicative (FiberGroup H)) :=
    { carrier := {a | a.toAdd ∈ χ.ker}
      one_mem' := χ.ker.zero_mem
      mul_mem' := fun ha hb => χ.ker.add_mem ha hb
      inv_mem' := fun ha => χ.ker.neg_mem ha }
  let B := D.map (central H)
  have hD : IsCompact (D : Set (Multiplicative (FiberGroup H))) :=
    (isClosed_eq hc (continuous_const (y := 0))).isCompact
  have hB : IsCompact (B : Set (Motions H)) := hD.image (central_cont H)
  have ht : ∀ g ∈ B, g * time H = time H * g := by
    rintro _ ⟨a,_,rfl⟩
    exact central_comm _ _
  have hs : (B : Set (Motions H)) ⊆ W := by
    rintro _ ⟨a,ha,rfl⟩
    exact hχ a.toAdd ha
  obtain ⟨Y,t,l,r,n,R,F,hf,hker⟩ := quotient_motions H B hB ht
  have hk : ∀ x y, F x = F y ↔ ∃ a ∈ χ.ker, act a x = y := by
    intro x y
    rw [hker]
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,he⟩
      exact ⟨a.toAdd,ha,he⟩
    · rintro ⟨a,ha,he⟩
      exact ⟨_,⟨Multiplicative.ofAdd a,ha,rfl⟩,he⟩
  obtain ⟨J,hJ⟩ := vertical_quotient H hf χ.ker hk χ hc rfl
  refine ⟨B,hB,hs,ht,Y,t,l,r,n,R,F,J,hf,hker,?_⟩
  by_cases he : d = 1
  · exact .base hJ he
  have hp := J.pos
  obtain ⟨Z,_,_,_,_,S,p,P,K⟩ := top_factor J (d-1) (by omega) (by omega)
  exact .step P hJ (by omega) (.zero (H := K))

omit [Nonempty Y] in
theorem improve_step (P : TopFactor H R π) (h : LieFiber H) (he : m+1=d)
    (J : FiniteOrder R m) (ih : Improve J k) : Improve H (k+1) := by
  intro W hw
  obtain ⟨U,hu,hl⟩ := P.carry J h W hw
  obtain ⟨B,hb,hs,ht,Y',_,_,_,_,R',b,J',hb',hkerb,hn⟩ := ih U hu
  obtain ⟨C,hc,hw',ht',hmap,honto,hinj⟩ := hl B hb hs ht
  obtain ⟨X',t',c',l',n',T',a,ha,hkera⟩ := quotient_motions H C hc ht'
  let H' := factor_order H ha
  have hbp : FactorMap T R' (b ∘ π) := ⟨hb'.cont.comp P.cont,hb'.onto.comp P.onto,
    fun x => (congrArg b (P.intertwine x)).trans (hb'.intertwine _)⟩
  obtain ⟨π',hp,hsq⟩ := ha.descend hbp (by
    intro x y hxy
    obtain ⟨g,hg,rfl⟩ := (hkera x y).mp hxy
    exact (hkerb _ _).mpr ⟨_,hmap g hg,P.project_apply J g x⟩)
  have hi : ∀ x y, π x = π y → a x = a y → x = y := by
    intro x y hπ hxy
    obtain ⟨g,hg,rfl⟩ := (hkera x y).mp hxy
    have eg := free_of_commute _ (ht _ (hmap g hg)) (π x) ((P.project_apply J g x).trans hπ.symm)
    rw [hinj g hg eg]
    rfl
  have hlift : ∀ x y, b (π x) = b (π y) → ∃ z, a z = a x ∧ π z = π y := by
    intro x y hxy
    obtain ⟨g,hg,heq⟩ := (hkerb _ _).mp hxy
    obtain ⟨q,hq,rfl⟩ := honto g hg
    exact ⟨q x, ((hkera _ _).mpr ⟨q,hq,rfl⟩).symm, (P.project_apply J q x).symm.trans heq⟩
  obtain ⟨hf,hP⟩ := horizontal_quotient H P h J' he H' ha hb' hp
    (fun x => (congrFun hsq x).symm) hi hlift
  exact ⟨C,hc,hw',ht',X',t',c',l',n',T',a,H',ha,hkera,.step hP hf he hn⟩

theorem PartialTower.improve (h : PartialTower H k) : Improve H k := by
  induction h with
  | zero => exact improve_zero _
  | @base X _ _ _ _ T d J k h he =>
    intro W hw
    refine ⟨⊥,isCompact_singleton, singleton_subset_iff.mpr (mem_of_mem_nhds hw), ?_,
      X,‹_›,‹_›,‹_›,‹_›,T,id,J,⟨continuous_id, surjective_id,fun _ => rfl⟩,?_,.base h he⟩
    · rintro g (hg : g = 1)
      rw [hg,one_mul,mul_one]
    · intro x y
      constructor
      · intro hxy
        exact ⟨1,rfl,hxy⟩
      · rintro ⟨g,(hg : g = 1),rfl⟩
        rw [hg]
        rfl
  | step P h he _ ih => exact improve_step P h he _ ih

/-- Each refinement retains the given factor and keeps the kernel in U. -/
theorem refine_tower (H : FiniteOrder T d) (k : ℕ) (J : FiniteOrder R m)
    (hp : FactorMap T R π) (hj : LieTower J) (U : Set (X × X))
    (hu : IsOpen U) (hd : ∀ x, (x,x) ∈ U) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : MetrizableSpace Z)
      (_ : Nonempty Z) (S : Z ≃ₜ Z) (p : X → Z) (K : FiniteOrder S d),
      FactorMap T S p ∧ PartialTower K k ∧ ∀ x y, p x = p y → π x = π y ∧ (x,y) ∈ U := by
  induction k with
  | zero =>
    refine ⟨X,‹_›,‹_›,‹_›,‹_›,T,id,H,⟨continuous_id,surjective_id,fun _ => rfl⟩,.zero,?_⟩
    intro x y hxy
    change x = y at hxy
    subst y
    exact ⟨rfl, hd x⟩
  | succ k ih =>
    obtain ⟨Z,_,_,_,_,S,p,K,hp',hn,hgood⟩ := ih
    obtain ⟨f,hf,he⟩ := hp'.descend hp (fun x y h => (hgood x y h).1)
    obtain ⟨V,hv,hv',hsub⟩ := push_control hp' U hu (fun x y h => (hgood x y h).2)
    obtain ⟨W,hw,hdiag⟩ := control K V hv hv'
    obtain ⟨W',hw',hfix⟩ := hj.compatibility K hf
    obtain ⟨B,_,hB,_,Z',t,c,l,n,S',b,K',hb,hker,hnew⟩ := hn.improve _ (inter_mem hw hw')
    have hc : FactorMap T S' (b ∘ p) := ⟨hb.cont.comp hp'.cont,hb.onto.comp hp'.onto,
      fun x => (congrArg b (hp'.intertwine x)).trans (hb.intertwine _)⟩
    refine ⟨Z',t,c,l,n,S',b ∘ p,K',hc,hnew,?_⟩
    intro x y h
    obtain ⟨g,hg,hgxy⟩ := (hker (p x) (p y)).mp h
    constructor
    · rw [he,comp_apply,comp_apply,← hgxy]
      exact (hfix g (fun i => (hB (B.pow_mem hg i)).2) (p x)).symm
    · apply hsub
      rw [← hgxy]
      exact hdiag g (hB hg).1 (p x)

/-- The finite-order implication of the Host–Kra–Maass structure theorem. -/
theorem finite_order : FiniteOrderInput IsNil := by
  rintro X _ _ _ _ T hm ⟨n,hn,h⟩
  cases n with
  | zero => omega
  | succ d =>
    let H : FiniteOrder T d := ⟨hm,h,by omega⟩
    apply presentation_of_step H
    intro Y _ _ _ _ R π J hp hj U hu hd
    obtain ⟨Z,t,c,l,n,S,p,K,hp',ht,hu'⟩ := refine_tower H d J hp hj U hu hd
    exact ⟨Z,t,c,l,n,S,p,K,hp',ht.tower le_rfl,hu'⟩

end NilBohr.HKM
