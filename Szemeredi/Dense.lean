module
public import Szemeredi.Threshold

/-! # An unconditional mixed theorem in every length at high density

We count the losses from A by measuring overlaps of its complement
with its cumulative translates. Two applications of pair recurrence
give a common threshold for every order of blocks. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Szemeredi
universe u v
namespace Dense

variable {k : ℕ} {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]
  (P : PSystem k G X) {A : Set X} {β : ℝ}

def good (A : Set X) (β t : ℝ) : Set G :=
  {g | β ≤ P.μ.real Aᶜ → ∀ j : Fin k, t < P.pairCorr Aᶜ j.succ g}

theorem gain (hA : MeasurableSet A) (g : G) (j : Fin (k+1)) :
    P.μ.real A - P.pairCorr A j g =
      P.μ.real Aᶜ - P.pairCorr Aᶜ j g := by
  let D := P.T (prefixMap j g) ⁻¹' A
  have hD : MeasurableSet D := (P.mp _).measurable hA
  have hc : P.μ.real Dᶜ = P.μ.real Aᶜ := (P.mp _).measureReal_preimage hA.compl.nullMeasurableSet
  change P.μ.real A - P.μ.real (A ∩ D) = P.μ.real Aᶜ - P.μ.real (Aᶜ ∩ Dᶜ)
  rw [← hc, ← measureReal_sdiff inter_subset_left (hA.inter hD),
    ← measureReal_sdiff inter_subset_right (hA.compl.inter hD.compl)]
  congr 1
  ext
  simp
  tauto

theorem mass (hA : MeasurableSet A) : P.μ.real Aᶜ = 1 - P.μ.real A := by
  rw [probReal_compl_eq_one_sub hA]

theorem good_sub {d t L : ℝ} (hA : MeasurableSet A) (hd : d ≤ P.μ.real A)
    (hL : L < d - k * (1 - d - t)) (hβ : L < 1 - β - k * β) :
    good P A β t ⊆ above (P.corr A) L := by
  intro g hg
  change L < P.corr A g
  have h (b : ℝ) (hb : ∀ j : Fin k,
      P.μ.real Aᶜ - P.pairCorr Aᶜ j.succ g ≤ b) :
      P.μ.real A - P.corr A g ≤ k*b := by
    refine (P.corr_loss hA g).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    simp_rw [gain P hA]
    exact hsum
  by_cases hm : β ≤ P.μ.real Aᶜ
  · have hh := h (1-d-t) (fun j => sub_le_sub (by rw [mass P hA]; linarith) (hg hm j).le)
    linarith
  · have hh := h β fun j => (sub_le_self _ (show 0 ≤ P.pairCorr Aᶜ j.succ g from
      measureReal_nonneg)).trans (not_le.mp hm).le
    linarith [mass P hA]

theorem first {r : ℕ} (hβ : 0 < β) (hA : MeasurableSet A)
    (hr : 2/β ≤ ((r+1 : ℕ) : ℝ)) :
    IPstar (U k r) (good P A β (β^2/2)) := by
  by_cases hm : β ≤ P.μ.real Aᶜ
  · refine (IPstar.inter (u := r) (Finset.univ : Finset (Fin k)) (by simp : (Finset.univ : Finset (Fin k)).card ≤ k)
      (fun j => {g | β^2/2 < P.pairCorr Aᶜ j.succ g})
      (fun j _ => P.pair_IPstar_half hA.compl j.succ hβ hm hr)).mono ?_
    exact fun _ hg _ j => hg j (Finset.mem_univ _)
  · intro l hl
    cases l with
    | nil => have := U_pos k r; simp at hl; omega
    | cons x l =>
      exact ⟨x,⟨[x],(List.nil_sublist _).cons_cons _,by simp,by simp⟩,fun he => (hm he).elim⟩

theorem second {r : ℕ} (hβ : 0 < β) (hA : MeasurableSet A)
    (hr : 2/(β^2/2) ≤ ((r+1 : ℕ) : ℝ)) {a : G} (ha : a ∈ good P A β (β^2/2)) :
    IPstar (U k r) {g | a*g ∈ good P A β ((β^2/2)^2/2)} := by
  by_cases hm : β ≤ P.μ.real Aᶜ
  · let D (j : Fin k) := Aᶜ ∩ P.T (prefixMap j.succ a) ⁻¹' Aᶜ
    refine (IPstar.inter (u := r) (Finset.univ : Finset (Fin k))
      (by simp : (Finset.univ : Finset (Fin k)).card ≤ k)
      (fun j => {g | (β^2/2)^2/2 < P.pairCorr (D j) j.succ g})
      (fun j _ => P.pair_IPstar_half (hA.compl.inter ((P.mp _).measurable hA.compl))
        j.succ (by positivity) (ha hm j).le hr)).mono ?_
    intro g hg _ j
    refine lt_of_lt_of_le (hg j (Finset.mem_univ _)) (measureReal_mono ?_)
    rintro x ⟨⟨hx,_⟩,hx'⟩
    refine ⟨hx,?_⟩
    simp only [mem_preimage,prefix_mul,P.mul]
    exact hx'.2
  · intro l hl
    cases l with
    | nil => have := U_pos k r; simp at hl; omega
    | cons x l =>
      exact ⟨x,⟨[x],(List.nil_sublist _).cons_cons _,by simp,by simp⟩,fun he => (hm he).elim⟩

theorem one_good (hβ : 0 < β) (h1 : β ≤ 1) : (1 : G) ∈ good P A β (β^2/2) := by
  intro h j
  rw [PSystem.pairCorr,prefixMap_one,show P.T 1 = id from funext P.one,preimage_id,inter_self]
  nlinarith

end Dense

/-- This includes a nonempty interval below k/(k+1) for every positive k. -/
theorem mixed_dense {k : ℕ} {δ β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (h1 : 0 < 1 - β - k * β) (h2 : 0 < δ - k * (1 - δ - (β^2/2)^2/2)) :
    UniformMixed.{u,v} k δ := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/β)
  obtain ⟨u,hu⟩ := exists_nat_gt (2/(β^2/2))
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min h1 h2)
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  let r₀ := U k r
  let u₀ := U k u
  have hr₀ : 0 < r₀ := U_pos _ _
  refine ⟨r₀,b,lower r₀,fun s => U 2 (max r₀ s),fun s => U (2^s) u₀,
    fun s => lower (U (2^s) u₀),hr₀,hb,lower_pos _,fun s =>
      ⟨(le_max_right r₀ s).trans (le_U _ _),U_pos _ _,lower_pos _⟩,?_⟩
  intro G _ _ X _ P A hA hm
  have law := P.invariant_orbit_law A hA
  have hfirst : IPstar r₀ (Dense.good P A β (β^2/2)) :=
    Dense.first P hβ hA (by push_cast; linarith)
  have hsub := Dense.good_sub P hA hm (lt_min_iff.mp ht').2 (lt_min_iff.mp ht').1
  have hbig : Dense.good P A β (β^2/2) ⊆ above (P.corr A) t := by
    intro g hg
    apply hsub
    intro hd j
    exact lt_of_le_of_lt (by nlinarith [sq_nonneg (β^2/2),
      mul_le_mul_of_nonneg_left (show β^2/2 ≤ 1 by nlinarith) (sq_nonneg β)]) (hg hd j)
  have hlow := above_anti (P.corr A) hbt.le
  refine ⟨hfirst.mono (hbig.trans hlow),?_,?_⟩
  · have hd := density_common law {1} hr₀ hbt (by rw [common_one]; exact hfirst.mono hbig)
    rwa [common_one] at hd
  intro s _ l hl
  obtain ⟨h,hbl,hlen,hh⟩ := hfirst.block (s := s) l hl
  have hf : (↑(fullFP h) : Set G) ⊆ Dense.good P A β (β^2/2) := by
    intro a he
    rcases mem_fullFP.mp he with rfl | he
    · exact Dense.one_good P hβ hβ'
    · exact hh he
  have hi : IPstar (U (2^s) u₀) (common (above (P.corr A) t) (fullFP h)) := by
    apply IPstar.inter (fullFP h) (by simpa only [hlen] using card_fullFP h)
      (fun a => {g | a*g ∈ above (P.corr A) t})
    intro a ha
    exact (Dense.second P hβ hA (r := u) (by push_cast; linarith) (hf ha)).mono
      (fun _ hg => hsub hg)
  exact ⟨h,hbl,hlen,hf.trans (hbig.trans hlow),hi.mono (common_mono hlow _),
    density_common law (fullFP h) (U_pos _ _) hbt hi⟩

end Szemeredi
