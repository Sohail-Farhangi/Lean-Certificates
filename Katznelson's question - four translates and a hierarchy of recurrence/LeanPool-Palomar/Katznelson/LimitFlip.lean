module
public import Katznelson.Odometer

/-! Closed estimates on the limit system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open Set TopologicalSpace

theorem transfer {D : Set C.Names} (h : IsClosed D) (k : ℕ)
    (he : ∀ n ≥ k, ∀ x, C.sample n x 1 ∈ D) (p : C.omegaSpace) :
    p.val ∈ D := by
  have ht : C.tail k ⊆ D := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact he _ hn _
  exact closure_minimal ht h (mem_iInter.mp p.property k)

def out (t : ℤ) (p : C.Names) := hopf (p.2 0 t)

theorem out_cont (t : ℤ) : Continuous (C.out t) :=
  hopf_cont.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))

theorem short_all (p : C.omegaSpace) (i : Fin 4) :
    Near (C.out 0 p) (C.out i.val p) := by
  intro j
  let g (x : C.Names) := |C.out 0 x j - C.out i.val x j|
  have hc : Continuous g := (((continuous_apply j).comp (C.out_cont _)).sub
    ((continuous_apply j).comp (C.out_cont _))).abs
  refine C.transfer (isClosed_le hc continuous_const) 0 (fun n _ x => ?_) p
  change |hopf ((C.A n).F 0 (x+0) 1) j - hopf ((C.A n).F 0 (x+i.val) 1) j| ≤ _
  rw [add_zero]
  exact C.short n x 1 i j

theorem flip_all (p : C.omegaSpace) {k : ℕ} {s : ℤ} (hs : s ∈ (C.E k).V.S) :
    Near (C.out s p) (-C.out 0 p) := by
  intro j
  let g (x : C.Names) := |C.out s x j - -(C.out 0 x j)|
  have hc : Continuous g := (((continuous_apply j).comp (C.out_cont _)).sub
    ((continuous_apply j).comp (C.out_cont _)).neg).abs
  refine C.transfer (isClosed_le hc continuous_const) (k+1) (fun n hn x => ?_) p
  change |hopf ((C.A n).F 0 (x+s) 1) j - -hopf ((C.A n).F 0 (x+0) 1) j| ≤ _
  rw [add_zero]
  exact C.flipped hn x 1 hs j

theorem flip_pos (p : C.omegaSpace) {r : ℕ} (hr : r ∈ C.chosen) :
    Near (C.out 0 (C.system r p)) (-C.out 0 p) := by
  obtain ⟨k,s,hs,rfl⟩ := hr
  rcases le_or_gt 0 s with h|h
  · rw [show (s.natAbs:ℤ) = s by omega]
    change Near (C.out (s+0) p) _
    rw [add_zero]
    exact C.flip_all p hs
  rw [show (s.natAbs:ℤ) = -s by omega]
  intro j
  have hh := C.flip_all (C.system (-s) p) hs j
  change |C.out (-s+s) p j - -C.out 0 (C.system (-s) p) j| ≤ _ at hh
  rw [neg_add_cancel,sub_neg_eq_add,add_comm] at hh
  rw [Pi.neg_apply,sub_neg_eq_add]
  exact hh

def counter (p : C.Names) : ZMod 4 := ZMod.castHom
  (show 4 ∣ (C.A 0).T by rw [C.base]; exact dvd_refl _) (ZMod 4) (p.1 0)

theorem count_shift (p : C.Names) (i : ℤ) :
    C.counter (C.shift i p) = C.counter p + i := by
  unfold counter
  simp only [shift,map_add,map_intCast]

def label (p : C.omegaSpace) : Fin 4 := ⟨(C.counter p).val,ZMod.val_lt _⟩

theorem label_all (p : C.omegaSpace) (j : Fin 4) :
    ∃ i : Fin 4, C.label (C.system i.val p) = j := by
  let d : ZMod 4 := j.val - C.counter p
  refine ⟨⟨d.val,ZMod.val_lt _⟩,Fin.ext ?_⟩
  change (C.counter (C.shift d.val p)).val = _
  rw [C.count_shift,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold d
  rw [add_sub_cancel,ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

def reversal : Reversal C.system C.chosen where
  v p := C.out 0 p
  c := C.label
  cv := (C.out_cont _).comp continuous_subtype_val
  cc := by
    let j := ZMod.castHom (show 4 ∣ (C.A 0).T by rw [C.base]; exact dvd_refl _) (ZMod 4)
    exact (continuous_of_discreteTopology (f := fun u : ZMod (C.A 0).T =>
      (⟨(j u).val,ZMod.val_lt _⟩ : Fin 4))).comp
        ((continuous_apply 0).comp continuous_subtype_val.fst)
  unit _ := hopf_unit _
  cycles := C.label_all
  fixed r hr _ p := by
    apply Fin.ext
    change (C.counter (C.shift r p)).val = _
    rw [C.count_shift,Int.cast_natCast,(ZMod.natCast_eq_zero_iff r 4).mpr (C.divides r hr),
      add_zero]
    rfl
  slow p i := by
    change Near (C.out 0 p) (C.out ((i.val:ℤ)+0) p)
    rw [add_zero]
    exact C.short_all p i
  flip r h _ p := C.flip_pos p h

end Chain

end Katznelson.Tower
end
