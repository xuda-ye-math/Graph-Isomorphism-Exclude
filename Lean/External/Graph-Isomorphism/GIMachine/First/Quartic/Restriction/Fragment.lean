module

public import GIMachine.First.Quartic.Restriction.Offset
public import GIMachine.First.Quartic.Restriction.Matrix

@[expose] public section

/-!
# Fragment representatives and source-cell selection

A row position determines the source row and the left multiplier. The
left action order is preserved when forming the new representative.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

variable {b : ∀ a, List (H a)}

theorem reps_count (h : Word Γ (fun a => perms (R a) (b a))) :
    Num Γ (fun a => (b a).length) :=
  count (l := b) (f := fun a => (R a).action) h

theorem fragment_count (hl : Word Γ (fun a => side (R a) (L a)))
    (hb : Word Γ (fun a => perms (R a) (b a))) :
    Num Γ (fun a => ((L a).fragments (b a)).rows.length) :=
  ((side_count hl).mul (reps_count hb)).congr fun _ => (Side.fragments_length ..).symm

theorem fragment_get (hp : Num Γ p) (hl : Word Γ (fun a => side (R a) (L a)))
    (hb : Word Γ (fun a => perms (R a) (b a)))
    {i : ∀ a, Fin ((L a).fragments (b a)).rows.length} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => fragment (R a) (L a) (((L a).fragments (b a)).rows.get (i a))) := by
  let parent := fun a => source (L a).rows (b a) (i a)
  let slot := fun a => position (L a).rows (b a) (i a)
  have hu := get (l := b) (f := fun a => (R a).action) (i := slot) hb hp
    (position_num (l := fun a => (L a).rows) (b := b) (i := i) (reps_count hb) hi)
  have hx := side_get hl hp (i := parent) (Atom.Prime.divide hi (reps_count hb))
  apply Word.congr (hu.mul hx hp)
  intro a
  refine Eq.trans ?_ (congrArg (fragment (R a) (L a))
    (source_position (L a).rows (b a) (i a)).symm)
  simp only [fragment,map_mul,slot,parent]

theorem fragments_word (hp : Num Γ p) (hl : Word Γ (fun a => side (R a) (L a)))
    (hb : Word Γ (fun a => perms (R a) (b a))) :
    Word Γ (fun a => side (R a) ((L a).fragments (b a))) := by
  let l := fun a => ((L a).fragments (b a)).rows
  let k := fun a => (l a).length
  have hw := fragment_get (Γ := Γ.bindFin k) (H := fun z => H z.1)
    (I := fun z => I z.1) (L := fun z => L z.1) (b := fun z => b z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1) (i := Sigma.snd)
    (hp.liftFin k) (hl.liftFin k) (hb.liftFin k) (Num.finIndex Γ k)
  have h := fragment_count hl hb
  apply (h.put.append (Restrict.flatMap_word (l := l)
    (f := fun a => fragment (R a) (L a)) h hw)).congr
  intro a
  simp only [side,Codec.list,List.length_map,List.flatMap_map]
  rfl

theorem request_word (hp : Num Γ p)
    (hl : Word Γ (fun a => side (R a) (L a))) (hb : Word Γ (fun a => side (R a) (B a)))
    (hc : Word Γ (fun a => matrix (R a) (L a) (B a) (c a)))
    (hr : Word Γ (fun a => perms (R a) (b a)))
    {P : ∀ a, Subgroup (H a)} {n : ∀ a, Name (P a)}
    (hn : Word Γ (fun a => perms (R a) (n a).gens))
    {i : ∀ a, Fin ((L a).fragments (b a)).rows.length}
    {j : ∀ a, Fin ((B a).fragments (b a)).rows.length}
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => request (R a) (L a) (B a) (c a) (n a)
      (((L a).fragments (b a)).rows.get (i a)) (((B a).fragments (b a)).rows.get (j a))) := by
  let x := fun a => source (L a).rows (b a) (i a)
  let y := fun a => source (B a).rows (b a) (j a)
  have hc' := cell_word hp (side_count hb) hc (i := x) (j := y)
    (Atom.Prime.divide hi (reps_count hr)) (Atom.Prime.divide hj (reps_count hr))
  exact First.Labels.writePair hn (First.Labels.writePair (fragment_get hp hl hr (i := i) hi)
    (First.Labels.writePair (fragment_get hp hb hr (i := j) hj)
      (hc'.congr fun a => congrArg₂
        (fun u v => cell (R a) (c a u.1 v.1))
        (source_position (L a).rows (b a) (i a)).symm
        (source_position (B a).rows (b a) (j a)).symm)))

end GI.RAM.First.Quartic.Restriction
