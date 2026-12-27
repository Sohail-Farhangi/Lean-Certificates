module
public import Revision.UMinimal

/-! The corner projects onto the given group. Its labels need not act faithfully. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
    {T : G} {Z : Process} {φ : D →* G}

structure Corner (T : G) (Z : Process) (φ : D →* G) where
  e : Ultra
  one : e ∈ Fiber T Z 1
  idem : e + e = e
  division : ∀ x ∈ Fiber T Z 1, x+e = x → ∃ y ∈ Fiber T Z 1, y+x = e
  covers : ∀ d, (Fiber T Z (φ d)).Nonempty

theorem corner (he : Z.Ergodic) (h : ∀ d, Good T Z (φ d)) :
    Nonempty (Corner T Z φ) := by
  have hh := fun d => has he (h d)
  obtain ⟨e,he',hi,hd⟩ := anchor (S := Fiber T Z 1)
    ⟨(compact ..).isClosed,by simpa using hh 1,Set.Subset.rfl,
      fun _ hp _ hq => by simpa using plus hp hq⟩
  exact ⟨⟨e,he',hi,hd,hh⟩⟩

namespace Corner
variable (C : Corner T Z φ)
structure Point where
  label : D
  p : Ultra
  live : p ∈ Fiber T Z (φ label)
  unitL : C.e + p = p
  unitR : p + C.e = p

instance : One C.Point :=
  ⟨⟨1,C.e,by rw [map_one]; exact C.one,C.idem,C.idem⟩⟩
instance : Mul C.Point :=
  ⟨fun x y => ⟨x.label*y.label,x.p+y.p,by rw [map_mul]; exact plus x.live y.live,
    by rw [← add_assoc,x.unitL],by rw [add_assoc,y.unitR]⟩⟩

def atLabel (d : D) {p : Ultra} (hp : p ∈ Fiber T Z (φ d)) : C.Point :=
  ⟨d,C.e+p+C.e,by simpa using plus (plus C.one hp) C.one,
    by simp only [← add_assoc,C.idem],by simp only [add_assoc,C.idem]⟩

theorem cover (d : D) : ∃ x : C.Point, x.label = d :=
  ⟨C.atLabel d (C.covers d).choose_spec,rfl⟩

omit [ContinuousMul G] in
theorem eq_of {x y : C.Point} (h : x.label = y.label) (k : x.p = y.p) : x = y := by
  cases x; cases y; congr

theorem solve (x : C.Point) : ∃ y : C.Point, y*x = 1 := by
  obtain ⟨z,hz⟩ := C.cover x.label⁻¹
  have he : φ (z*x).label = 1 := by change φ (z.label*x.label) = _; simp [hz]
  obtain ⟨p,hp,h⟩ := C.division _ (he ▸ (z*x).live) (z*x).unitR
  let y := C.atLabel 1 (p:=p) (by rw [map_one]; exact hp)
  refine ⟨y*z,C.eq_of ?_ ?_⟩
  · change (1*z.label)*x.label = 1; simp [hz]
  change ((C.e+p+C.e)+z.p)+x.p = C.e
  change p+(z.p+x.p) = C.e at h
  rw [add_assoc,add_assoc,← add_assoc C.e z.p,z.unitL,add_assoc,h,C.idem]

instance : Inv C.Point := ⟨fun x => (C.solve x).choose⟩
instance : Group C.Point :=
  Group.ofLeftAxioms (fun x y z => C.eq_of (mul_assoc x.label y.label z.label)
    (add_assoc x.p y.p z.p)) (fun x => C.eq_of (one_mul x.label) x.unitL)
    (fun x => (C.solve x).choose_spec)

def π : C.Point →* D where
  toFun := Point.label
  map_one' := rfl
  map_mul' _ _ := rfl

omit [ContinuousMul G] in
theorem filter_le (x : C.Point) : baseF x.p ≤ around := x.live.2.1

@[simp] theorem prod_p (x y : C.Point) : (x*y).p = x.p + y.p := rfl
omit [ContinuousMul G] in
@[simp] theorem one_p : (1 : C.Point).p = C.e := rfl

end Corner

end Katznelson.Lifting
end
