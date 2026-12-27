module
public import Revision.FullPeriod
public import Revision.TailSpin
public import Revision.Driven

/-! Lemma 19.2 in the bounded-complexity arithmetic test basis, with prescribed divisibility. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


open Tower NilBohr.Alweiss

structure Upgrade (q A B k : ℕ) (ε τ : ℝ) (L : Finset C(Spin,ℝ)) where
  p : ℕ
  more : q < p
  D : Set ℕ
  finite : D.Finite
  nonempty : D.Nonempty
  legal : ∀ d ∈ D, B < d ∧ A ∣ d ∧ d < p
  hits : HitsAt D (k+1) ε
  P : Spin → Spin
  cont : Continuous P
  action : ∀ d ∈ insert 1 D, ∀ z : Spin,
    dist (P (rot (d • root p)*z)) (rot (root q) * P z) < τ
  average : ∀ F ∈ L, ∀ z : Spin,
    |mean (fun i : Fin p => F (P (rot (grid i)*z))) - ∫ y, F y ∂law| < τ

theorem lemma19_2 {q A : ℕ} (hq : 2 ≤ q) (hA : 0 < A) (B k : ℕ)
    {ε τ : ℝ} (he : 0 < ε) (ht : 0 < τ) (L : Finset C(Spin,ℝ)) :
    Nonempty (Upgrade q A B k ε τ L) := by
  obtain ⟨b,hb,δ,hd,hm⟩ := mixer hq (half_pos ht)
  let T := (B+2)*(A*b)
  have hT : B+2 ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have hdiv : A*b ∣ T := dvd_mul_left _ _
  obtain ⟨W⟩ := real_word (show 0 < T by omega) hb (k+1) hd he
  obtain ⟨f,hf,h⟩ := read_clock W (by omega) (by omega) ((dvd_mul_left _ _).trans hdiv)
  obtain ⟨P,hP,hfast⟩ := hm f hf
  obtain ⟨C,a,hC,ha,hav⟩ := whole_period L ht
  obtain ⟨N,hN,hdN,hslow⟩ := slow_factor ha (half_pos ht) hC q
  obtain ⟨E,hE,hrot⟩ := raise N
  have hN' : 0 < N := by omega
  have hp := W.pos
  have hq' : q < W.N*N := hN.trans_le (Nat.le_mul_of_pos_left _ hp)
  have hbig : T ≤ W.N := Nat.le_of_dvd hp W.divides
  refine ⟨⟨W.N*N,hq',W.S,?_,?_,?_,W.hits,fun z => P (E z)*a z,
    (hP.comp hE).mul ha,?_,hav _ _ W.pos hN' hdN P E hrot⟩⟩
  · exact (Set.finite_Iio W.N).subset (fun d hv => (W.legal d hv).2.2)
  · obtain ⟨d,hv,_⟩ := W.hits 1 one_pos (by omega) (fun _ => .atom 0 1 one_pos)
      (fun _ => (one_coeff (a:=0) (by simp)).trans (by omega))
    exact ⟨d,hv⟩
  · intro d hv
    obtain ⟨hx,hy,hz⟩ := W.legal d hv
    exact ⟨by omega,((dvd_mul_right _ _).trans hdiv).trans hy,
      hz.trans_le (Nat.le_mul_of_pos_right _ hN')⟩
  intro d hv z
  have hv' : d < W.N := by
    rcases hv with rfl | hv
    · omega
    exact (W.legal d hv).2.2
  rw [hrot,smul_comm N d,root_link hp hN',← mul_assoc (rot (root q))]
  exact (Drive.TwoSided.pair ..).trans_lt
    (by linarith [hslow W.N d hv' z,hfast _ (h d hv) (E z)])

end Katznelson.Sampler
end
