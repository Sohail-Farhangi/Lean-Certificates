module
public import Revision.XQSubtract

/-! Subtracting a low pivot cannot introduce a high-degree leading label. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

def below (F : Finset Pol) (d : ℕ) := F.filter (fun p => p.natDegree ≤ d)
def above (F : Finset Pol) (d : ℕ) := F.filter (fun p => d < p.natDegree)

theorem lower {p : Pol} : p ∈ below F d ↔ p ∈ F ∧ p.natDegree ≤ d := Finset.mem_filter
theorem upper {p : Pol} : p ∈ above F d ↔ p ∈ F ∧ d < p.natDegree := Finset.mem_filter

theorem Proper.part (h : Proper F) (hP : P ⊆ F) : Proper P :=
  ⟨fun _ hp => h.1 _ (hP hp),fun _ hp => h.2 _ (hP hp)⟩

theorem chop_low (hb : b.natDegree ≤ d) (D : Finset ℤ) :
    below (chop F D b) d ⊆ chop (below F d) D b := by
  intro q h
  obtain ⟨h,h'⟩ := lower.mp h
  obtain ⟨hn,p,hp,a,ha,rfl⟩ := chop_mem.mp h
  have hs : (bend p a).natDegree ≤ d := by
    simpa only [sub_add_cancel] using (natDegree_add_le _ _).trans (max_le h' hb)
  exact chop_mem.mpr ⟨hn,p,lower.mpr ⟨hp,by rwa [bend_degree] at hs⟩,a,ha,rfl⟩

theorem chop_high {M : Multiset Badge} (h : Covers M (above F d))
    (hb : b.natDegree ≤ d) (D : Finset ℤ) : Covers M (above (chop F D b) d) := by
  intro r hr
  obtain ⟨he,h'⟩ := upper.mp hr
  obtain ⟨_,p,hp,a,_,rfl⟩ := chop_mem.mp he
  have hd : d < (bend p a).natDegree :=
    lt_of_not_ge fun hn => h'.not_ge (Lifting.Averaging.Degree.minus hn hb)
  have hl := subtract_label (hb.trans hd.le) (hb.trans h'.le)
  have hn := hb.trans_lt hd
  rw [bend_degree] at hd
  rw [hl,transport,ite_eq_right (show (label (bend p a)).1 ≠ b.natDegree from Ne.symm hn.ne),bend_label (Nat.zero_le d |>.trans_lt hd)]
  exact h _ (upper.mpr ⟨hp,hd⟩)


end Katznelson.Progression
end
