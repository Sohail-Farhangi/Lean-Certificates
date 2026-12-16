module
public import Katznelson.SwitchFine

/-! After choosing the high-dimensional reducer one can meet every grid constraint beyond any prescribed lower bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t J H r T : ℕ} {ε η ν : ℝ} (D : Reducer (Fin r) t η)

theorem wide_grid (hK : 2 ≤ K) (hd : 3*K ≤ d) (hr : r = rows d (4*J) H)
    (hJ : 0 < J) (hH : 0 < H) (hT : 0 < T) (hn : 0 < ν)
    (hc : 2*((4*J:ℕ):ℝ)+2 ≤ ν*H) (hj : 1/(J:ℝ) ≤ η)
    (he : 0 < ε) (ht : ε ≤ D.tol) (U : ℕ) :
    ∃ (N m A k : ℕ) (l : Probes.Axis r m → ℕ),
      U < N ∧ Function.Injective l ∧ (∀ i, (l i).Prime) ∧
      Scale K d t N J H r m A k T ε η ν D l := by
  obtain ⟨A,hA,ha⟩ := factor he (1+2*d)
  let v := 2*(4*(4*A+1)+1)^2
  let c := r*(4*v)
  have hr' : 0 < r := by rw [hr,rows]; positivity
  have hc' : 0 < c := by unfold c v; positivity
  obtain ⟨N,hb,hN,hπ,hs⟩ := above D (U+d+(1+H+T*(64*(H+4*J)))*c)
  obtain ⟨hu,hk,hl,hy⟩ := count_grid (H:=H) (J:=J) (T:=T) hc'
    (show d < N by omega) (by omega)
  let m := v*N
  have hsize : Fintype.card (Probes.Axis r m) = c*N := by
    simp only [Probes.Axis,Point,Fintype.card_prod,Fintype.card_fin,m,c,mul_assoc]
  have hcf : 4*m ≤ N^2 := by
    apply le_trans (Nat.le_mul_of_pos_left _ hr')
    simpa only [m,c,mul_assoc] using hk
  have hm := Channels.base_power hN 5 (by decide)
  obtain ⟨l,hi,hq⟩ := fresh_primes (hN.trans hm)
    (hsize.le.trans (hk.trans (Nat.pow_le_pow_left hm 2)))
  refine ⟨N,m,A,c*N,l,by omega,hi,fun i => (hq i).1,hN,by omega,hsize,hk,hA,hJ,hH,hT,
    hy,hr,?_,hl,fun i => (hq i).2.1,?_,hπ,hc,hn,hj,he,ht,?_,hK,hd,hu,hs⟩
  · change _ ≤ (2*(4*(4*A+1)+1)^2*N)/2+1
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    omega
  · exact fun i => by simpa only [← pow_mul] using (hq i).2.2
  exact (add_le_add_left (fine hN hcf) _).trans ha

end Katznelson.Switches
end
