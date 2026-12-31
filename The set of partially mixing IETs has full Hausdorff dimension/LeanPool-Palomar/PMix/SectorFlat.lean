module

public import PMix.SectorUnion

/-! # Enlarging a patch without losing its pair symmetries -/
@[expose] public section
namespace PMix.Sectors
open Set

variable {X Y : Type*} {B : X → X → Y} {U V : Set X} {z : X} {c : Y}


def Flat (B : X → X → Y) (U : Set X) (c : Y) : Prop :=
    ∀ i ∈ U, ∀ j ∈ U, i ≠ j → B i j = c

theorem Flat.cross (h : Flat B U c) (t : TransitiveOn B U) (k : TransitiveOn B V)
    (hz : z ∈ U) (hv : z ∈ V) {a : X} (ha : a ∈ U) (ha' : a ∉ V)
    {x y : X} (hx : x ∈ U) (hy : y ∈ V) (hn : y ∉ U) :
    B x y = c ∧ B y x = c := by
  obtain ⟨f,hf,_,_,fo,fe⟩ := t x hx a ha
  obtain ⟨g,hg,_,_,go,ge⟩ := k y hy z hv
  have he : a ≠ z := by rintro rfl; contradiction
  constructor
  · rw [← fe x y,hf,fo y hn,← ge a y,go a ha',hg]
    exact h _ ha _ hz he
  rw [← fe y x,hf,fo y hn,← ge y a,go a ha',hg]
  exact h _ hz _ ha he.symm

theorem Flat.join (h : Flat B U c) (t : TransitiveOn B U) (k : TransitiveOn B V)
    (hz : z ∈ U) (hv : z ∈ V) {a : X} (ha : a ∈ U) (ha' : a ∉ V) :
    Flat B (U ∪ V) c := by
  have h₀ {x y : X} (hx : x ∈ U) (hy : y ∈ U ∪ V) (hn : x ≠ y) :
      B x y = c ∧ B y x = c := by
    by_cases h' : y ∈ U
    · exact ⟨h x hx y h' hn,h y h' x hx hn.symm⟩
    exact h.cross t k hz hv ha ha' hx (hy.resolve_left h') h'
  intro i hi j hj hij
  by_cases hu : i ∈ U
  · exact (h₀ hu hj hij).1
  by_cases hu' : j ∈ U
  · exact (h₀ hu' hi hij.symm).2
  have hi' := hi.resolve_left hu
  have hj' := hj.resolve_left hu'
  obtain ⟨f,hf,hm,hin,_,he⟩ := k i hi' z hv
  rw [← he i j]
  exact (h₀ (hf.symm ▸ hz) (.inr (hm hj')) (fun h' ↦ hij (hin hi' hj' h'))).1

end PMix.Sectors
