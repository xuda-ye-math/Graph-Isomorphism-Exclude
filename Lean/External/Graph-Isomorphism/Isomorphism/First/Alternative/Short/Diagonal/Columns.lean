module

public import Isomorphism.First.Alternative.Short.Number.Program
public import Isomorphism.First.Alternative.Short.Second.Wire
public import GIMachine.First.Atom.Pointwise.Columns

@[expose] public section

/-!
# The two visible columns of a source permutation

The source action is a disjoint union of the top and local actions.
Both projections can be read from any source table without knowing a
word for the element in an abstract generating set.
-/

namespace GI.RAM.ShortRead

open Formula First GI.Faithful First.Image

namespace Shape

variable {α : Type} {Γ : Context α} {d : α → ℕ} {r : ∀ a, Short (d a)}

theorem first_column (h : Shape Γ r) {g : ∀ a, (r a).Source}
    (hg : Scan.Table Γ (fun a => (r a).onSource (g a))) :
    Scan.Table Γ (fun a => (r a).onTop ((r a).first (g a))) :=
  Atom.Pointwise.left_table (m := fun a => (r a).localDegree) h.topDegree hg
    (fun a => Lift.left ((r a).onTop ((r a).first (g a)),
      (r a).onLocal ((r a).second (g a))))

theorem second_column (h : Shape Γ r) {g : ∀ a, (r a).Source}
    (hg : Scan.Table Γ (fun a => (r a).onSource (g a))) :
    Scan.Table Γ (fun a => (r a).onLocal ((r a).second (g a))) := by
  let n := fun a => (r a).localDegree
  let m := fun a => (r a).topDegree
  let j := fun z : Σ a, Fin (n a) => Fin.natAdd (m z.1) z.2
  have ht := h.topDegree.liftFin n
  have read := (hg.liftFin n).apply (j := j) (ht.add (Num.finIndex Γ n))
  apply Scan.table h.localDegree
  apply (read.sub ht).congr
  rintro ⟨a,i⟩
  have e := Lift.right ((r a).onTop ((r a).first (g a)),
    (r a).onLocal ((r a).second (g a))) i
  change ((r a).onSource (g a) (Fin.natAdd (m a) i)).val - m a = _
  rw [show (r a).onSource (g a) (Fin.natAdd (m a) i) =
      Fin.natAdd (m a) ((r a).onLocal ((r a).second (g a)) i) from e,
    Fin.val_natAdd,Nat.add_sub_cancel_left]

variable {X : α → Type} (xs : ∀ a, List (X a)) (f : ∀ a, X a → (r a).Source)

theorem first_list (h : Shape Γ r)
    (hg : PermList Γ (fun a => (xs a).map fun x => (r a).onSource (f a x))) :
    PermList Γ (fun a => (xs a).map fun x => (r a).onTop ((r a).first (f a x))) := by
  let k := fun a => (xs a).length
  have hw := mapped (l := xs) (f := fun a x => (r a).onSource (f a x)) h.degree hg
  apply Atom.Probe.mapTables (l := xs) _ (hg.count.congr (fun _ => List.length_map _))
  exact (h.liftFin k).first_column (g := fun z => f z.1 ((xs z.1).get z.2)) hw

theorem second_list (h : Shape Γ r)
    (hg : PermList Γ (fun a => (xs a).map fun x => (r a).onSource (f a x))) :
    PermList Γ (fun a => (xs a).map fun x => (r a).onLocal ((r a).second (f a x))) := by
  let k := fun a => (xs a).length
  have hw := mapped (l := xs) (f := fun a x => (r a).onSource (f a x)) h.degree hg
  apply Atom.Probe.mapTables (l := xs) _ (hg.count.congr (fun _ => List.length_map _))
  exact (h.liftFin k).second_column (g := fun z => f z.1 ((xs z.1).get z.2)) hw

end Shape

namespace Diagonal

variable {α : Type} {Γ : Context α} {m : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]

structure Visible (Γ : Context α) (u : ∀ a, G a →* Perm (m a))
    (c : ∀ a, GeneratorCoset (G a)) : Prop where
  gens : PermList Γ (fun a => (c a).generators.map (u a))
  rep : Scan.Table Γ (fun a => u a (c a).rep)

theorem visible (u : ∀ a, G a →* Perm (m a)) (c : ∀ a, GeneratorCoset (G a))
    (hm : Num Γ m)
    (hc : Word Γ (fun a => (Payload.cosetCodec (m a)).put ((c a).project (u a)))) :
    Visible Γ u c := by
  obtain ⟨hg,hr⟩ := FourLists.split_list hm (fun a => (c a).generators.map (u a))
    (fun a => (Codec.permutation (m a)).put (u a (c a).rep)) hc
  exact ⟨hg,hr⟩

end Diagonal

end GI.RAM.ShortRead
