module
public import Witness.Refine

/-! Successive finite stages of the label argument. -/
@[expose] public section
noncomputable section
namespace Witness.PET
open Finset
variable {L G : Type} [AddCommGroup L] [AddCommGroup G]
  {g : Gauge L} {l : ℕ → L} {P : Set (MapB G)} {s : Block} {u : MapB G}

theorem stages (red : Reduced g l P s u) (hP : P.Finite) (h0 : ∀ p ∈ P, p ∅ = 0)
    (v : L) (δ ε : ℝ) (he : 0 < ε) (C : Type) [Finite C] [Nonempty C]
    (w : ℕ → L) (j : ℕ) (hj : ↑j * ε ≤ δ/2) :
    ∃ t, s ⊆ t ∧ ∃ X : Set G, X.Finite ∧ ∀ c : G → C, ∃ x ∈ X,
      Hit g l P s v δ c x t ∨ ∃ z, Chain g l P s v δ ε w j c x t z := by
  classical
  induction j with
  | zero =>
    exact ⟨s,Subset.refl _,{0},Set.finite_singleton _,
      fun _ => ⟨0,rfl,.inr ⟨_,Chain.start h0⟩⟩⟩
  | succ j ih =>
    have hle : ↑j * ε ≤ δ/2 := by push_cast at hj; linarith
    obtain ⟨t,ht,X,hX,hx⟩ := ih hle
    obtain ⟨t',htt,Y,hY,hy⟩ := red.refineColors hP t ht X hX (w (j+1) - w j) ε he C
    let U := Set.image2 (· + ·) Y X
    have hu : U.Finite := hY.image2 _ hX
    let V := Set.image2 (· - ·) U (u '' (↑t'.powerset))
    have hv : V.Finite := hu.image2 _ ((finite_toSet _).image _)
    refine ⟨t',ht.trans htt,U ∪ V,hu.union hv,?_⟩
    intro c
    obtain ⟨z,hz,E,hE,hb,hup⟩ := hy c
    obtain ⟨x,hx',hit|⟨a,ha⟩⟩ := hx (fun a => c (z + a))
    · obtain ⟨D,hd,hd',hc⟩ := hit
      refine ⟨z+x,.inl ⟨z,hz,x,hx',rfl⟩,.inl ⟨D,hd.trans htt,hd',?_⟩⟩
      intro p hp
      rw [add_assoc]
      exact hc p hp
    · refine ⟨z+x-u E,.inr ⟨z+x,⟨z,hz,x,hx',rfl⟩,u E,
          ⟨E,mem_powerset.mpr hE,rfl⟩,rfl⟩,?_⟩
      exact ha.step h0 ht htt hE hb he hj (hup x hx')

theorem Reduced.close (h : Reduced g l P s u) (graphs : Graphs g)
    (hP : P.Finite) (h0 : ∀ p ∈ P, p ∅ = 0) : Finds g l P s := by
  intro v δ hd C _ _
  obtain ⟨m,w,hw⟩ := graphs v (δ/2) (by positivity) C
  let ε := (δ/2) / (m+1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hm : (m : ℝ) * ε ≤ δ/2 := by
    calc
      _ ≤ ((m : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨t,ht,X,hX,hx⟩ := stages h hP h0 v δ ε he C w m hm
  refine ⟨t,ht,X,hX,?_⟩
  intro c
  obtain ⟨x,h,hit|⟨z,hz⟩⟩ := hx c
  · exact ⟨x,h,hit⟩
  · obtain ⟨i,j,hij,hj,heq,ho⟩ := hw z
    exact False.elim (hz.proper i j hij hj heq ho)
end Witness.PET
