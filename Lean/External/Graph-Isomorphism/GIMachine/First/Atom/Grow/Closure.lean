module

public import GIMachine.First.Image.Normal
public import GITheory.Group.Services.Search.Descend

@[expose] public section

/-!
# Normal closure and commutators along a faithful embedding

Transport the exact order of the compressed generators. The faithful
permutation domain can have any numbering with the same cardinality.
-/

noncomputable section

namespace GI.RAM.First.Atom.Grow

open Formula GI.Service Image
open GI.Faithful (Perm)

variable {b : ℕ}

def bracket (s l : List (Perm b)) := Image.normal s (NormalList.commutators l l)

section Map

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (f : G →* Perm b) (hf : Function.Injective f)

include hf in
theorem reduce_map (l : List G) :
    (D.reduce l).map f = compressGenerators (l.map f) :=
  (Window.compress_map f hf D.member_iff groupMember_spec l).symm

omit [DecidableEq G] in
theorem commutators_map (l t : List G) :
    (NormalList.commutators l t).map f = NormalList.commutators (l.map f) (t.map f) := by
  simp only [NormalList.commutators, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, map_commutatorElement]

include hf in
theorem bracket_map (hb : Fintype.card X = b) (s l : List G) :
    (NormalList.bracket D.ρ D.points s l l).map f =
      bracket (s.map f) (l.map f) := by
  rw [NormalList.bracket, Image.normal_map D.ρ D.faithful D.points D.covers f hf hb,
    commutators_map, bracket]

include hf in
theorem trivial_map (l : List G) :
    Service.trivial (l.map f) = Service.trivial l := by
  apply Bool.eq_iff_iff.mpr
  simp [Service.trivial, map_eq_one_iff f hf]

include hf in
theorem abelian_map {m : ℕ} (A : Piece G m) :
    Service.trivial (NormalList.commutators (A.gens.map f) (A.gens.map f)) = A.abelian := by
  rw [← commutators_map, trivial_map f hf]
  rfl

include hf in
theorem grow_map (hb : Fintype.card X = b) {S : Subgroup G} {m : ℕ} (s : List G) (A : Piece S m) :
    (D.grow s A).map f =
      Image.normal (s.map f) (A.gens.map (f.comp S.subtype)) := by
  rw [Domain.grow, Domain.normal, Image.normal_map D.ρ D.faithful D.points D.covers f hf hb,
    List.map_map]
  rfl

end Map

variable {α : Type} {Γ : Context α} {b : α → ℕ}
    {s l : (a : α) → List (Perm (b a))}

theorem bracket_word (hs : PermList Γ s) (hl : PermList Γ l) (hb : Num Γ b) :
    PermList Γ (fun a => bracket (s a) (l a)) :=
  hs.normal (hl.commutators hl hb) hb

theorem isTrivial (hl : PermList Γ l) (hb : Num Γ b) :
    Num Γ (fun a => bit (Service.trivial (l a))) := by
  apply (hl.included (PermList.empty b) hb).congr
  intro a
  rw [show listGroup ([] : List (Perm (b a))) = ⊥ by simp [listGroup],
      le_bot_iff, ← Service.trivial_iff]

theorem test {p : α → Bool} (hs : PermList Γ s) (hl : PermList Γ l)
    (hp : Num Γ (fun a => bit (p a))) :
    PermList Γ (fun a => if p a then s a else l a) := by
  apply (Word.iteEq hp (Num.const Γ 1) hs hl).congr
  intro a
  cases he : p a <;> simp [he]

end GI.RAM.First.Atom.Grow
