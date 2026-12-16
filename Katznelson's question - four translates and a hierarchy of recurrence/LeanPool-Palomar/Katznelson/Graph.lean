module
public import Katznelson.Names

/-! A minimal subsystem of the graph closure. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace
variable {X : Type} [TopologicalSpace X] {T : System X} {V : Set X}

structure Coding (T : System X) (V : Set X) where
  M : Set (X × Bits)
  ne : M.Nonempty
  closed : IsClosed M
  sub : M ⊆ hull T V
  stable : (T.prod σ).Invariant M
  minimal : ((T.prod σ).Restricted M stable).Minimal

namespace Coding
variable (C : Coding T V)
abbrev move := (T.prod σ).Restricted C.M C.stable
instance : Nonempty C.M := C.ne.to_subtype

variable [CompactSpace X]
instance : CompactSpace C.M := isCompact_iff_compactSpace.mp C.closed.isCompact

theorem exists_code (T : System X) (V : Set X) [Nonempty X] : Nonempty (Coding T V) := by
  obtain ⟨M,hs,hn,hc,hi,hm⟩ := System.min_inside
    ((range_nonempty _).mono subset_closure) isClosed_closure (hull_invariant T V)
  exact ⟨M,hn,hc,hs,hi,hm⟩

def factorX [T2Space X] (hm : T.Minimal) : Factor C.move T where
  f z := z.val.1
  cont := continuous_fst.comp continuous_subtype_val
  onto := by
    have h : Prod.fst '' C.M = univ := by
      apply System.Minimal.full hm (C.ne.image _) (C.closed.isCompact.image continuous_fst).isClosed
      rintro i _ ⟨x,hx,rfl⟩
      exact ⟨_,C.stable i hx,rfl⟩
    intro x
    obtain ⟨z,hz,hx⟩ := show x ∈ Prod.fst '' C.M by rw [h]; trivial
    exact ⟨⟨z,hz⟩,hx⟩
  intertwine _ _ := rfl

def symbols := Prod.snd '' C.M

omit [CompactSpace X] in
theorem sym_stable : σ.Invariant C.symbols := by
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨_,C.stable j hz,rfl⟩

def second : Factor C.move (σ.Restricted C.symbols C.sym_stable) where
  f z := ⟨z.val.2,z.val,z.property,rfl⟩
  cont := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  onto := by
    rintro ⟨_,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  intertwine _ _ := rfl

def model : Binary where
  states := C.symbols
  ne := C.ne.image _
  closed := (C.closed.isCompact.image continuous_snd).isClosed
  stable := C.sym_stable
  minimal := C.second.minimal C.minimal

theorem avoids [T2Space X] (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    {R : Set ℕ} (hbad : ¬ T.Returns R V) : C.model.Avoids R := by
  constructor
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨z,rfl⟩ := (C.factorX hm).onto x
    exact ⟨C.second.f z,hull_true (C.sub z.property) ho (by rw [T.zero]; exact hx)⟩
  · rintro ⟨n,hr,hpos,⟨_,z,hz,rfl⟩,hy,he⟩
    change z.2 (0+(n:ℤ)) = true at he
    rw [zero_add] at he
    exact hull_no_pair (C.sub hz) hbad hr hpos hy he

theorem cover {F : Finset ℤ} (hc : ∀ x, ∃ i ∈ F, T i x ∈ V) :
    ∀ y : C.model.states, ∃ i ∈ F, C.model.act i y ∈ C.model.one := by
  rintro ⟨_,z,hz,rfl⟩
  obtain ⟨i,hi,hz'⟩ := hull_cover (C.sub hz) hc
  exact ⟨i,hi,show z.2 (0+i) = true by rw [zero_add]; exact hz'⟩

end Coding
end Katznelson
end
