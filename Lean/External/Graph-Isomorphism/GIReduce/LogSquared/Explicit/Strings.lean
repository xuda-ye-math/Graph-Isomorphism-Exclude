module

public import GIReduce.LogSquared.Explicit.Program
public import GIReduce.Table.Entries

@[expose] public section

/-!
# String transport on a quotient by an explicit compatible table
-/

namespace GI.LogSquared.Explicit

variable {v : ℕ} {c : Cover (Fin v)}

open GI.Faithful

/-- Only the orbit computation uses the cover degree as a composition bound.
The table request stays in the quotient with its original parameter. -/
def numbered (c : Cover (Fin v)) : Numbered v v c.group where
  action := c.group.subtype
  injective := c.group.subtype_injective
  gens := c.generators
  generated := c.generated
  classBound := (GammaHat.perm (X := Fin v) (by simp)).subgroup _

variable (c) {n : ℕ} (ρ : RightAction c.denote (Fin n)) (a b : Fin n → Bits)

def cell (i j : Fin n) : Reply c :=
  if a i = b j then Tables.transporter (numbered c) (ρ.comap c.project) i j else none

theorem cell_bound (i j : Fin n) {z : GeneratorCoset c.group}
    (h : cell c ρ a b i j = some z) :
    z.generators.length ≤ n * (2 * c.generators.length) := by
  rw [cell] at h
  split at h
  · rw [Tables.transporter,Option.map_eq_some_iff] at h
    obtain ⟨_,_,rfl⟩ := h
    simpa [numbered] using Sift.stabilizerList_length (ρ.comap c.project) i c.generators
  contradiction

theorem cell_exact :
    (fun i j => projected c (cell c ρ a b i j)) = stringTable ρ a b := by
  funext i j
  rw [cell,projected,projected_solutions,stringTable]
  split
  · rw [Tables.transporter_exact]
    exact Set.ext fun y => by
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨hx,‹a i = b j›⟩
      intro hy
      obtain ⟨x,rfl⟩ := c.project_surjective y
      exact ⟨x,hy.1,rfl⟩
  · change c.project '' (∅ : Set c.group) = _
    rw [Set.image_empty]
    exact Set.ext fun _ => iff_of_false id fun h => ‹a i ≠ b j› h.2

def asTable : Request c :=
  .table n ρ (cell c ρ a b) (by rw [cell_exact]; exact stringTable_compatible ρ a b)

theorem asTable_correct (r : Reply c) :
    Complete c (asTable c ρ a b).solutions r ↔
    Complete c (Request.strings (c := c) n ρ a b).solutions r := by
  simp only [asTable,Request.solutions,cell_exact]
  have he : Matches ρ (stringTable ρ a b) = {g | ∀ i, a i = b (ρ.act i g)} :=
    Set.ext (stringTable_iff ρ a b)
  rw [he]

end GI.LogSquared.Explicit

