module

public import GIMachine.First.Atom.General.Product
public import GIMachine.First.Atom.Recover

@[expose] public section

/-!
# Exact paired lifting through an arbitrary homomorphism

The paired list retains the order and multiplicities of the source
generators. Sift the target pair against the target points first,
then complete the base with all source points. Projecting the first
component gives the literal result of the domain lift. No membership
or surjectivity assumption is needed for this computation.
-/

namespace GI.RAM.First.Atom.General.Paired

open Formula Image

variable {α : Type} {Γ : Context α} (v w : α → View)

theorem query (y : ∀ a, (w a).G)
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ (fun a => (w a).n))
    (hy : Scan.Table Γ (fun a => (w a).act (y a))) :
    Scan.Table Γ (fun a => (view (v a) (w a)).act (1,y a)) := by
  have hi : Scan.Table Γ (fun a => (v a).act 1) := by
    apply Word.congr (Scan.Table.identity hn)
    intro a
    simp only [map_one]
  exact Pointwise.join_table hn hm hi hy
    (fun a => left (v a) (w a) (1,y a)) (fun a => right (v a) (w a) (1,y a))

variable (f : ∀ a, (v a).G →* (w a).G) (s : ∀ a, List (v a).G)
    (y : ∀ a, (w a).G) (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ (fun a => (w a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (s a).map ((w a).act.comp (f a))))

include hn hm hs ht

theorem pairs : PermList Γ (fun a =>
    ((s a).map ((MonoidHom.id _).prod (f a))).map (view (v a) (w a)).act) := by
  let z := fun a x => (view (v a) (w a)).act (x,f a x)
  have h := Pointwise.join_list (m := fun a => (w a).n) s (fun a => (v a).act) z
    (fun a => (w a).act.comp (f a)) hn hm hs ht
    (fun a x => left (v a) (w a) (x,f a x)) (fun a x => right (v a) (w a) (x,f a x))
  apply Word.congr h
  intro a
  dsimp only
  rw [List.map_map]
  rfl

theorem lift (hy : Scan.Table Γ (fun a => (w a).act (y a))) :
    Scan.Table Γ (fun a => (v a).act ((v a).D.lift (w a).D (f a) (s a) (y a))) := by
  let u := fun a => view (v a) (w a)
  let b := fun a => (s a).map ((MonoidHom.id _).prod (f a))
  let xs := fun a => (w a).D.points.map (Sum.inr (α := (v a).X))
  let ys := fun a => (v a).D.points.map (Sum.inl (β := (w a).X))
  let g := fun a => ((1 : (v a).G),y a)
  have h := Recover.recover u b xs ys g (hn.add hm) (pairs v w f s hn hm hs ht)
    (target_points v w hn hm) (source_points v w hn) (query v w y hn hm hy)
  exact Pointwise.left_table (m := fun a => (w a).n) hn h (fun a =>
    left (v a) (w a) (Sift.recover (u a).D.ρ (xs a) (ys a) (b a) (g a)))

end GI.RAM.First.Atom.General.Paired
