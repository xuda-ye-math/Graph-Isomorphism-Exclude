module

public import GIMachine.First.Atom.Probe.Prune

@[expose] public section

/-!
# Exact orbit lists in a numbered faithful domain

Each pass expands the list in breadth-first order and compares image labels.
The number of stored representatives is always bounded by the degree of
the action being traversed. It may differ from the permutation degree.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image
open GI.Faithful (Perm)

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    {n : α → ℕ} {xs ys : ∀ a, List (Perm (n a))}

theorem expand (hn : Num Γ n) (hs : PermList Γ xs) (ht : PermList Γ ys) :
    PermList Γ (fun a => Sift.expand (xs a) (ys a)) := by
  let m := fun a => (ys a).length
  have h := hs.letters hn
  let l := fun a => (Sift.letters (xs a)).length
  have hx := (ht.entries hn).liftFin (fun z => l z.1)
  have hy := (h.liftFin m).entries (hn.liftFin m)
  have prod := hx.mul hy ((hn.liftFin m).liftFin (fun z => l z.1))
  exact ht.append (ht.cross h (f := fun _ a b => a*b)
    ((h.liftFin m).map (f := fun z b => (ys z.1).get z.2 * b) prod))

theorem expanded (t : ∀ a, List (v a).G) (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (ht : PermList Γ (fun a => (t a).map (v a).act)) :
    PermList Γ (fun a => (Sift.expand (s a) (t a)).map (v a).act) := by
  apply Word.congr (expand hn hs ht)
  intro a
  simp only [Sift.expand, Sift.letters, List.map_append, List.flatMap_map,
    List.map_flatMap, List.map_map, Function.comp_def, map_inv, map_mul]

def space (n b : ℕ) := b+1+b*((n+1)*(n+1))

theorem space_num {b : α → ℕ} (hn : Num Γ n) (hb : Num Γ b) :
    Num Γ (fun a => space (n a) (b a)) :=
  let w := hn.add (Num.const Γ 1)
  (hb.add (Num.const Γ 1)).add (hb.mul (w.mul w))

theorem list_size {n b : ℕ} (l : List (Perm n)) (hl : l.length ≤ b) :
    ((Codec.permutation n).list.put l).length ≤ space n b := by
  apply ((Codec.permutation n).list_length_le _ ((n+1)*(n+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl)
  · rw [← pow_two]
    exact Tables.Size.permutation le_rfl g

def Computes (Γ : Context α) (v : α → View) (k : ∀ a, (v a).G → ℕ) : Prop :=
  ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i z, Δ.val (r i) z = Γ.val i (e z)) →
    ∀ g : ∀ z, (v (e z)).G, Scan.Table Δ (fun z => (v (e z)).act (g z)) →
    Num Δ (fun z => k (e z) (g z))

theorem orbitOf {X : α → Type} [∀ a, DecidableEq (X a)] [∀ a, Fintype (X a)]
    (ρ : ∀ a, RightAction (v a).G (X a)) (x : ∀ a, X a)
    (k : ∀ a, (v a).G → ℕ)
    (he : ∀ a g h, k a g = k a h ↔ (ρ a).act (x a) g = (ρ a).act (x a) h)
    (hn : Num Γ (fun a => (v a).n)) (hb : Num Γ (fun a => Fintype.card (X a)))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hk : Computes Γ v k) :
    PermList Γ (fun a => (Sift.orbitReps (ρ a) (x a) (s a)).map (v a).act) := by
  let l := fun a i => Sift.stages (ρ a) (x a) (s a) i
  let w := fun a i => (Codec.permutation (v a).n).list.put ((l a i).map (v a).act)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  refine Word.iterate (v := w) ?_ hb ?_ (space_num hn hb) ?_
  · apply Word.congr ((PermList.empty _).cons (Scan.Table.identity hn))
    intro a
    simp only [w, l, Sift.stages, List.map_cons, List.map_nil, map_one]
  · let u := fun z : α × ℕ => v z.1
    let m := fun z : α × ℕ => s z.1
    let t := fun z : α × ℕ => l z.1 z.2
    have old : PermList Δ (fun z => (t z).map (u z).act) := Word.input Δ none
    have hm : Num Δ (fun z => (u z).n) := hn.pull Prod.fst some (fun _ _ => rfl)
    have hgen : PermList Δ (fun z => (m z).map (u z).act) :=
      Word.pull hs Prod.fst some (fun _ _ => rfl)
    let full := fun z => Sift.expand (m z) (t z)
    have hf := expanded u m t hm hgen old
    let Θ := Δ.bindFin fun z => (full z).length
    have hkeys := hk Θ (fun z => z.1.1) (fun i => some (some i)) (fun _ _ => rfl)
      (fun z => (full z.1).get z.2) (read u full hm hf)
    apply Word.congr (prune u full (X := fun z => X z.1)
      (fun z => ρ z.1) (fun z => x z.1) (fun z => k z.1) (fun z => he z.1) hm hf hkeys)
    intro z
    simp only [w,l,full,t,u,m,Sift.stages]
  · intro a i _
    apply list_size
    rw [List.length_map]
    exact (Sift.reached_card (ρ a) (x a) (s a) i).symm.le.trans (Finset.card_le_univ _)

theorem label (x : ∀ a, (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    Computes Γ v (fun a g => ((v a).e ((v a).D.ρ.act (x a) g)).val) := by
  intro β Δ e r hr g hg
  exact move (fun z => v (e z)) (fun z => x (e z)) g
    (hn.pull e r hr) (hx.pull e r hr) hg

theorem orbit (x : ∀ a, (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    PermList Γ (fun a => (Sift.orbitReps (v a).D.ρ (x a) (s a)).map (v a).act) := by
  refine orbitOf v s (X := fun a => (v a).X) (fun a => (v a).D.ρ) x
    (fun a g => ((v a).e ((v a).D.ρ.act (x a) g)).val) ?_ hn (hn.congr fun a => (v a).size.symm) hs (label v x hn hx)
  intro a g h
  simp only [Fin.val_inj, Equiv.apply_eq_iff_eq]

end GI.RAM.First.Atom.Probe
