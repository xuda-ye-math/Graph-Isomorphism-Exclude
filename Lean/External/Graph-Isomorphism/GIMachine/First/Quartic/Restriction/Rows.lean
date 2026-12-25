module

public import GIMachine.First.Quartic.Restriction.Jobs

@[expose] public section

/-!
# Uniform access to the two side lists and the rectangular matrix

The variables range over an arbitrary family of finite input words. Both
row types, the group, and the faithful degree can vary across the family.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

theorem frame_word {w : α → Bits} (h : Word Γ w) :
    Word Γ (fun a => Driver.frame (w a)) :=
  (h.length.put.append h).congr fun _ => (Driver.frame_word _).symm

theorem read_rect (h : Word Γ (fun a => rect (R a) (L a) (B a) (c a))) :
    Word Γ (fun a => side (R a) (L a)) ∧ Word Γ (fun a => side (R a) (B a)) ∧
    Word Γ (fun a => matrix (R a) (L a) (B a) (c a)) :=
  ⟨(First.Labels.readPair h).1, First.Labels.readPair (First.Labels.readPair h).2⟩

theorem make_rect (hl : Word Γ (fun a => side (R a) (L a)))
    (hb : Word Γ (fun a => side (R a) (B a)))
    (hc : Word Γ (fun a => matrix (R a) (L a) (B a) (c a))) :
    Word Γ (fun a => rect (R a) (L a) (B a) (c a)) :=
  First.Labels.writePair hl (First.Labels.writePair hb hc)

theorem count {l : ∀ a, List (I a)} {f : ∀ a, I a → Perm (p a)}
    (h : Image.PermList Γ (fun a => (l a).map (f a))) :
    Num Γ (fun a => (l a).length) :=
  h.count.congr fun _ => List.length_map _

theorem get {l : ∀ a, List (I a)} {f : ∀ a, I a → Perm (p a)}
    (h : Image.PermList Γ (fun a => (l a).map (f a))) (hp : Num Γ p)
    {i : ∀ a, Fin (l a).length} (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => f a ((l a).get (i a))) := by
  let j := fun a => (i a).cast (List.length_map (f := f a)).symm
  exact Word.congr (h.get hp (i := j) hi) fun a => by simp [j,List.get_eq_getElem]

theorem side_count (h : Word Γ (fun a => side (R a) (L a))) :
    Num Γ (fun a => (L a).rows.length) :=
  count (l := fun a => (L a).rows) (f := fun a i => (R a).action ((L a).label i)) h

theorem side_get (h : Word Γ (fun a => side (R a) (L a))) (hp : Num Γ p)
    {i : ∀ a, Fin (L a).rows.length} (hi : Num Γ (fun a => (i a).val)) :
    Scan.Table Γ (fun a => (R a).action ((L a).label ((L a).rows.get (i a)))) :=
  get (l := fun a => (L a).rows) (f := fun a i => (R a).action ((L a).label i)) h hp hi

theorem side_entries (h : Word Γ (fun a => side (R a) (L a))) (hp : Num Γ p) :
    Scan.Table (Γ.bindFin fun a => (L a).rows.length)
      (fun z => (R z.1).action ((L z.1).label ((L z.1).rows.get z.2))) := by
  let k := fun a => (L a).rows.length
  exact side_get (H := fun z : Σ a, Fin (k a) => H z.1)
    (I := fun z => I z.1) (Γ := Γ.bindFin k) (p := fun z => p z.1)
    (d := fun z => d z.1) (L := fun z : Σ a, Fin (k a) => L z.1) (R := fun z => R z.1)
    (h.liftFin k) (hp.liftFin k) (i := Sigma.snd) (Num.finIndex Γ k)

end GI.RAM.First.Quartic.Restriction
