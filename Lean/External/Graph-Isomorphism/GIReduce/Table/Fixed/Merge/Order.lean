module

public import GIReduce.Table.Fixed.Merge.Listed
public import GIReduce.Table.Primitive.Exhaustive

@[expose] public section

/-!
# Counting permutations before listing them

Compute the exact order of the child image by sifting the projected
stabilizer generators on the child set. If a list is needed, use that
order as the cap. The list contains one representative for every image
element. The order computation alone does not list the image.
-/

namespace GI.Tables.Image

variable {H : Type} [Group H] {q : ℕ} (ρ : RightAction H (Fin q))
    (l : List H)

def order : ℕ :=
  let a := RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin q)))
  let xs := List.finRange q
  Sift.order (Sift.tentative a xs (Sift.strongList a xs (l.map ρ.toPerm)))

variable (hl : listGroup l = ⊤)

include hl in
theorem order_exact : order ρ l = Nat.card ρ.toPerm.range := by
  let a := RightAction.ofPerm (MonoidHom.id (Equiv.Perm (Fin q)))
  have hi : Function.Injective a.toPerm := by
    rw [show a = _ from rfl, RightAction.toPerm_ofPerm]
    exact Function.injective_id
  have he := (Sift.strongList_correct a (Sift.isBase_of_faithful a hi (List.finRange q)
    List.mem_finRange (listGroup (l.map ρ.toPerm)))).2.2.order_eq
  rw [listGroup_map, hl, Subgroup.map_top] at he
  exact he

include hl in
theorem list_complete : (list ρ l (order ρ l)).isSome :=
  Option.isSome_iff_exists.mpr (complete _ _ (order_exact ρ l hl).ge)

def all := (list ρ l (order ρ l)).get (list_complete ρ l hl)

theorem all_cover : Covers ρ (all ρ l hl) :=
  (covers ρ l hl (Option.some_get (list_complete ρ l hl)).symm).2

theorem all_bound : (all ρ l hl).length ≤ order ρ l :=
  (covers ρ l hl (Option.some_get (list_complete ρ l hl)).symm).1

theorem all_length : (all ρ l hl).length = Nat.card ρ.toPerm.range :=
  le_antisymm ((all_bound ρ l hl).trans (order_exact ρ l hl).le)
    (range_le _ (all_cover ρ l hl))

theorem list_distinct {cap : ℕ} {z : List H} (h : list ρ l cap = some z) :
    (z.map ρ.actEquiv).Nodup := by
  have he : ρ.actEquiv = (action ρ).act 1 := by
    ext g i
    rfl
  rw [he]
  cases cap with
  | zero => contradiction
  | succ k =>
    obtain ⟨_, m, rfl, _⟩ := Bounded.search_success (ρ := action ρ) (x := 1)
      (s := l) (n := 0) h (by simp [Sift.stages])
    exact Sift.stages_nodup _ _ _ _

theorem all_distinct : ((all ρ l hl).map ρ.actEquiv).Nodup :=
  list_distinct ρ l (Option.some_get (list_complete ρ l hl)).symm

end GI.Tables.Image
