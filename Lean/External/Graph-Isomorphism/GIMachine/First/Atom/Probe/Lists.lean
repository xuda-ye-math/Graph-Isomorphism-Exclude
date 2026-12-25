module

public import GIMachine.First.Atom.View
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Scanning visible permutations in their original order

Every test may use a computed permutation or a list entry. The selected
list and the optional first witness are encoded in the same counted format.
An empty list represents failure and a singleton represents success.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (x : ∀ a, (v a).X) (g : ∀ a, (v a).G)

theorem length (hs : PermList Γ (fun a => (s a).map (v a).act)) :
    Num Γ (fun a => (s a).length) :=
  hs.count.congr (fun _ => List.length_map _)

theorem read (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act)) :
    Scan.Table (Γ.bindFin fun a => (s a).length)
      (fun z => (v z.1).act ((s z.1).get z.2)) :=
  entries (l := s) (f := fun a => (v a).act) hs hn

theorem move (hn : Num Γ (fun a => (v a).n))
    (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Num Γ (fun a => ((v a).e ((v a).D.ρ.act (x a) (g a))).val) := by
  apply ((hg.inv hn).apply (j := fun a => (v a).e (x a)) hx).congr
  intro a
  rw [← map_inv, View.agrees, map_inv, RightAction.inv_toPerm_apply]

theorem filter_eq {G : Type} {m : ℕ} (act : G → Perm m) (xs : List G) (p : G → Bool) :
    (xs.filter p).map act = xs.flatMap (fun z => if p z then [act z] else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.flatMap_cons]
    split <;> simp [ih]

theorem filter (p : ∀ a, (v a).G → Bool) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hp : Num (Γ.bindFin fun a => (s a).length)
      (fun z => bit (p z.1 ((s z.1).get z.2) = true))) :
    PermList Γ (fun a => ((s a).filter (p a)).map (v a).act) := by
  have h := singleIf (p := fun z => p z.1 ((s z.1).get z.2) = true)
    (read v s hn hs) hp
  apply Word.congr (collect (l := s)
    (fun a z => if p a z then [(v a).act z] else []) (length v s hs) h)
  intro a
  simp only [filter_eq]

theorem find (p : ∀ a, (v a).G → Bool) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hp : Num (Γ.bindFin fun a => (s a).length)
      (fun z => bit (p z.1 ((s z.1).get z.2) = true))) :
    PermList Γ (fun a => ((s a).find? (p a)).toList.map (v a).act) := by
  apply Word.congr (first (filter v s p hn hs hp) hn)
  intro a
  simp only [List.head?_map, List.head?_filter]
  cases (s a).find? (p a) <;> rfl

theorem short (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act)) :
    PermList Γ (fun a => ((v a).D.reduce (s a)).map (v a).act) := by
  apply Word.congr (hs.compressed hn)
  intro a
  simp only [View.reduce]

end GI.RAM.First.Atom.Probe
