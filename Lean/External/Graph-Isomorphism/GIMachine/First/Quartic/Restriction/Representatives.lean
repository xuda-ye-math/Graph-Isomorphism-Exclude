module

public import GIMachine.First.Quartic.Restriction.Last
public import GIMachine.First.Atom.General.Orbits.Test

@[expose] public section

/-!
# Emitting group representatives by their original row positions
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

variable {N : ∀ a, Subgroup (H a)} {n : ∀ a, Name (N a)}

theorem last_at (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    (hl : Word Γ (fun a => side (R a) (L a))) {i : ∀ a, Fin (L a).rows.length}
    (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => if last (L a) (N a) (L a).rows (i a) then 1 else 0) := by
  let k := fun a => (L a).rows.length
  let x := fun a j => (L a).label ((L a).rows.get j)
  have hx := side_get (i := i) hl hp hi
  have hy := side_entries hl hp
  have he := same_num (Γ := Γ.bindFin k) (H := fun z => H z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1)
    (N := fun z => N z.1) (n := fun z => n z.1)
    (x := fun z => x z.1 (i z.1)) (y := fun z => x z.1 z.2)
    (hp.liftFin k) (hn.liftFin k) (hx.liftFin k) hy
  have ht : Num (Γ.bindFin k) (fun z => Image.bit (i z.1 < z.2)) := by
    apply (Image.bit_not (Image.bit_isZero ((Num.finIndex Γ k).sub (hi.liftFin k)))).congr
    intro z
    rw [Nat.sub_eq_zero_iff_le,not_le]
    rfl
  apply (Image.bit_not (Atom.General.Orbits.witness (side_count hl) (fun a j =>
    i a < j ∧ Same (N a) (x a (i a)) (x a j)) (Image.bit_and ht he))).congr
  intro a
  split
  · exact Image.bit_true ((last_iff _ _ _ _).mp ‹_›)
  · exact Image.bit_false (mt (last_iff _ _ _ _).mpr ‹_›)

theorem groups_word [∀ a, DecidablePred (· ∈ N a)]
    (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    (hl : Word Γ (fun a => side (R a) (L a))) :
    Word Γ (fun a => side (R a) ((L a).groups (N a))) := by
  let ix := fun a => List.finRange (L a).rows.length
  let k := fun a => (ix a).length
  let ixAt := fun z : Σ a, Fin (k a) => (ix z.1).get z.2
  have hk : Num Γ k := (side_count hl).congr fun _ => List.length_finRange.symm
  have hi : Num (Γ.bindFin k) (fun z => (ixAt z).val) :=
    (Num.finIndex Γ k).congr fun z => by simp [ixAt, ix,List.get_eq_getElem]
  have hg := last_at (Γ := Γ.bindFin k) (H := fun z => H z.1)
    (I := fun z => I z.1) (L := fun z => L z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1)
    (N := fun z => N z.1) (n := fun z => n z.1) (i := ixAt)
    (hp.liftFin k) (hn.liftFin k) (hl.liftFin k) hi
  have hx := side_get (Γ := Γ.bindFin k) (H := fun z => H z.1)
    (I := fun z => I z.1) (L := fun z => L z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1) (i := ixAt)
    (hl.liftFin k) (hp.liftFin k) hi
  apply (Atom.Pointwise.select (l := ix) (fun a => last (L a) (N a) (L a).rows)
    (fun a i => (Codec.permutation (p a)).put ((R a).action ((L a).label ((L a).rows.get i))))
    hk hg hx).congr
  intro a
  simp only [side,Side.groups,← final_rows,Codec.list,List.flatMap_map,List.length_map]
  rfl

end GI.RAM.First.Quartic.Restriction
