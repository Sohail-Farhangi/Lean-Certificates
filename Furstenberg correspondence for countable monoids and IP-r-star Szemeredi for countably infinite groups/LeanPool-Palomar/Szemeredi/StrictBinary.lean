module

public import Szemeredi.Density
public import Szemeredi.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Fintype

/-! # Example 3.4 on the direct sum of binary vector spaces

The index is a nonzero vector of H.  Every indexed summand is again H.
The multiplicative wrapper permits direct application of the finite-products
definitions to this additive example.
-/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.BinaryExample

abbrev H := ℕ →₀ ZMod 2
abbrev Index := {a : H // a ≠ 0}
abbrev K := Index →₀ H
abbrev G := Multiplicative (H × K)

theorem countable_vectors (A B : Type) [Countable A] [Countable B] [Zero B] :
    Countable (A →₀ B) := by
  classical
  let code := fun f : A →₀ B => f.support.image (fun i => (i,f i))
  have h (f : A →₀ B) (i) (z) : (i,z) ∈ code f ↔ i ∈ f.support ∧ f i = z := by
    simp [code]
  refine Function.Injective.countable (f := code) ?_
  intro f g he
  ext i
  by_cases hf : i ∈ f.support
  · have hh := (h f i (f i)).mpr ⟨hf,rfl⟩
    rw [he,h] at hh
    exact hh.2.symm
  rw [Finsupp.notMem_support_iff.mp hf]
  by_contra hne
  have hh := (h g i (g i)).mpr ⟨Finsupp.mem_support_iff.mpr (Ne.symm hne),rfl⟩
  rw [← he,h] at hh
  exact hf hh.1

instance group_countable : Countable G := by
  have : Countable H := countable_vectors _ _
  have : Countable K := countable_vectors _ _
  exact inferInstanceAs (Countable (H × K))

def e (i : ℕ) : H := Finsupp.single i 1

theorem e_ne (i : ℕ) : e i ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h i
  simp [e] at he

instance infinite_index : Infinite Index := by
  apply Infinite.of_injective (fun i : ℕ => (⟨e i,e_ne i⟩ : Index))
  intro i j h
  by_contra hn
  have he := DFunLike.congr_fun (congrArg Subtype.val h) i
  simp [e,Finsupp.single_eq_of_ne hn] at he

def base (a : H) : G := Multiplicative.ofAdd (a,0)

def side (a : Index) (b : H) : G := Multiplicative.ofAdd (0,Finsupp.single a b)

def C : Set G := {x | ∃ a : Index, ∃ b : H, b ≠ 0 ∧ x = base a.val * side a b}

theorem twice (a : H) : a+a = 0 := by
  have he : ∀ x : ZMod 2, x+x = 0 := by decide
  ext i
  simp [he]

theorem sparse (x : G) (hx : x ∈ C) (a b : Index) (ha : x.toAdd.2 a ≠ 0)
    (hb : x.toAdd.2 b ≠ 0) : a = b := by
  obtain ⟨c,z,_,rfl⟩ := hx
  have h (d : Index) (hd : (base c.val * side c z).toAdd.2 d ≠ 0) : d = c := by
    by_contra hne
    change (0 + Finsupp.single c z : K) d ≠ 0 at hd
    rw [zero_add,Finsupp.single_eq_of_ne hne] at hd
    exact hd rfl
  exact (h a ha).trans (h b hb).symm

theorem sum_free (x y : G) (hx : x ∈ C) (hy : y ∈ C) : x*y ∉ C := by
  obtain ⟨a,u,hu,rfl⟩ := hx
  obtain ⟨b,v,hv,rfl⟩ := hy
  intro h
  by_cases he : a = b
  · subst b
    obtain ⟨c,z,_,hc⟩ := h
    have hf := congrArg (fun g : G => g.toAdd.1) hc
    change a.val + 0 + (a.val + 0) = c.val + 0 at hf
    rw [add_zero,twice,add_zero] at hf
    exact c.prop hf.symm
  apply he
  refine sparse _ h a b ?_ ?_
  · change ((0 + Finsupp.single a u) + (0 + Finsupp.single b v) : K) a ≠ 0
    simpa only [zero_add,Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne he,
      add_zero] using hu
  change ((0 + Finsupp.single a u) + (0 + Finsupp.single b v) : K) b ≠ 0
  simpa only [zero_add,Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (Ne.symm he)] using hv

theorem two : IPstar 2 Cᶜ := by
  rintro (_|⟨a,(_|⟨b,(_|⟨x,l⟩)⟩)⟩) hl <;> simp at hl
  by_cases ha : a ∈ C
  · by_cases hb : b ∈ C
    · exact ⟨a*b,⟨[a,b],List.Sublist.refl _,by simp,by simp⟩,sum_free a b ha hb⟩
    exact ⟨b,⟨[b],List.sublist_cons_self _ _,by simp,by simp⟩,hb⟩
  exact ⟨a,⟨[a],(List.nil_sublist _).cons_cons _,by simp,by simp⟩,ha⟩

theorem thick : dmp Cᶜ = 1 := by
  classical
  rw [dmp_one_iff]
  intro F
  let D := F.biUnion fun x => x.toAdd.2.support
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset D
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (insert a D)
  have he : a ≠ b := fun h => hb (Finset.mem_insert.mpr (Or.inl h.symm))
  have hb' : b ∉ D := fun h => hb (Finset.mem_insert.mpr (Or.inr h))
  refine ⟨side a (e 0) * side b (e 0),fun x hx h => ?_⟩
  have hz (i : Index) (hi : i ∉ D) : x.toAdd.2 i = 0 :=
    Finsupp.notMem_support_iff.mp (fun hm => hi (Finset.mem_biUnion.mpr ⟨x,hx,hm⟩))
  apply he
  refine sparse _ h a b ?_ ?_
  · change (x.toAdd.2 + (Finsupp.single a (e 0) + Finsupp.single b (e 0))) a ≠ 0
    simp [hz a ha,Finsupp.single_eq_of_ne he,e_ne]
  change (x.toAdd.2 + (Finsupp.single a (e 0) + Finsupp.single b (e 0))) b ≠ 0
  simp [hz b hb',Finsupp.single_eq_of_ne he.symm,e_ne]

theorem zero_coord (l : List ℕ) {i : ℕ} (hi : i ∉ l) : (l.map e).sum i = 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [List.map_cons,List.sum_cons,Finsupp.add_apply,ih hi.2]
    simp [e,Finsupp.single_eq_of_ne hi.1]

theorem binary_independent (l : List ℕ) (hd : l.Nodup) (hn : l ≠ []) : (l.map e).sum ≠ 0 := by
  obtain ⟨i,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  intro he
  have h := DFunLike.congr_fun he i
  rw [List.map_cons,List.sum_cons,Finsupp.add_apply,zero_coord t (List.nodup_cons.mp hd).1] at h
  simp [e] at h

theorem mapped_prod (f : H → G) (hz : f 0 = 1) (ha : ∀ x y, f (x+y) = f x * f y)
    (l : List ℕ) : (l.map (f ∘ e)).prod = f (l.map e).sum := by
  induction l with
  | nil => simp [hz]
  | cons i l ih => simp [ha,ih]

def word (f : H → G) (n : ℕ) := (List.range n).map (f ∘ e)

theorem word_length (f : H → G) (n) : (word f n).length = n := by simp [word]

theorem word_FP (f : H → G) (hz : f 0 = 1) (ha : ∀ x y, f (x+y) = f x * f y)
    (n : ℕ) {g : G} (h : g ∈ FP (word f n)) : ∃ a : Index, g = f a.val := by
  obtain ⟨t,ht,hn,rfl⟩ := h
  obtain ⟨l,hl,rfl⟩ := List.sublist_map_iff.mp ht
  exact ⟨⟨_,binary_independent l (hl.nodup List.nodup_range)
    (fun he => hn (he ▸ rfl))⟩,mapped_prod f hz ha l⟩

theorem side_zero (a) : side a 0 = 1 := by rw [side,Finsupp.single_zero]; rfl

theorem side_add (a x y) : side a (x+y) = side a x * side a y := by
  change Multiplicative.ofAdd ((0:H),Finsupp.single a (x+y)) =
    Multiplicative.ofAdd ((0:H)+0,Finsupp.single a x + Finsupp.single a y)
  rw [zero_add,Finsupp.single_add]

theorem from_base (n : ℕ) {g : G} (hg : g ∈ FP (word base n)) : ∃ a : Index, g = base a.val :=
  word_FP base rfl (by
    intro x y
    change Multiplicative.ofAdd (x+y,(0:K)) = Multiplicative.ofAdd (x+y,(0:K)+0)
    rw [add_zero]) n hg

theorem no_ip (a : Index) :
    ∃ s : Stream' G, ∀ g, Hindman.FP s g → g ∉ Cᶜ ∩ {x | base a.val * x ∈ Cᶜ} := by
  refine ⟨side a ∘ e,fun g hg hx => ?_⟩
  obtain ⟨n,l,hl,hn,rfl⟩ := finite_word_of_stream hg
  apply hx.2
  refine ⟨a,(l.map e).sum,binary_independent l (hl.nodup List.nodup_range) hn,?_⟩
  exact congrArg (base a.val * ·) (mapped_prod _ (side_zero a) (side_add a) l)

theorem not_mixed (r q : ℕ) (γ : ℝ) : ¬ Mixed 1 r q γ Cᶜ := by
  intro hm
  obtain ⟨h,⟨T,hs,hn,he⟩,hh,_,hi,_⟩ := hm (word base r) (word_length _ _)
  subst h
  rw [List.length_map] at hh
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hh
  have ht : t ≠ [] := hn t (by simp)
  have hp : t.prod ∈ FP (word base r) := ⟨t,by simpa using hs,ht,rfl⟩
  obtain ⟨a,ha⟩ := from_base _ hp
  obtain ⟨g,hg,hg'⟩ := hi (word (side a) q) (word_length _ _)
  obtain ⟨b,hb⟩ := word_FP (side a) (side_zero a) (side_add a) q hg
  have hmem : t.prod ∈ fullFP ([t].map List.prod) :=
    mem_fullFP.mpr (Or.inr ⟨[t.prod],List.Sublist.refl _,by simp,by simp⟩)
  exact hg' _ hmem ⟨a,b.val,b.prop,congrArg₂ (· * ·) ha hb⟩

theorem strictness : ∃ N : Set G, IPstar 2 N ∧ dmp N = 1 ∧
    ∀ r q : ℕ, ∀ γ : ℝ, ¬ Mixed 1 r q γ N :=
  ⟨Cᶜ,two,thick,not_mixed⟩

end Szemeredi.BinaryExample
