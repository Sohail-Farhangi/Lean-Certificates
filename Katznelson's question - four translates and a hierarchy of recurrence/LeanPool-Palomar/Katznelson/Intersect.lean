module
public import Katznelson.Boxes

/-! Positive recurrent sets remain Bohr recurrent after localization. -/
@[expose] public section
noncomputable section
namespace Katznelson

def positivePart (D : Set ℤ) : Set ℕ := {n | 0 < n ∧ (n:ℤ) ∈ D}

theorem Bohr.inside {R : Set ℕ} (hR : Bohr R) (B : Box)
    {D : Set ℤ} (hd : ∀ n ∈ R, 0 < n → (n:ℤ) ∉ D) :
    Bohr (positivePart (B.region \ D)) := by
  intro d hd' ε hε α
  obtain ⟨n,hn,hp,ht⟩ := hR (d+B.d) (by omega) _ (lt_min hε B.rad)
    (Fin.append α B.α)
  refine ⟨n,⟨hp,?_,hd n hn hp⟩,hp,?_⟩
  · intro i
    have hx := (lt_min_iff.mp (ht (Fin.natAdd d i))).2
    simpa using hx
  intro i
  have hx := (lt_min_iff.mp (ht (Fin.castAdd B.d i))).1
  simpa using hx

theorem Bohr.exists_pos {R : Set ℕ} (hR : Bohr R) : ∃ n ∈ R, 0 < n := by
  obtain ⟨n,hn,hp,_⟩ := hR 1 one_pos 1 one_pos (fun _ => 0)
  exact ⟨n,hn,hp⟩

end Katznelson
end
