module

public import GIMachine.First.Atom.Primitive.Stabilizer
public import GIMachine.First.Atom.Primitive.Hit

@[expose] public section

/-!
# Combining the two primitive cases

The optional probe answer has zero or one visible generator. Its
length decides which relay to use. Only the empty branch needs the
stabilizer call followed by dense recovery in the parent action.
-/

namespace GI.RAM.First.Atom.Route.Primitive

open Formula GI.Service Image

def Recovery : Prop :=
  ∀ {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤) (x : ∀ a, (v a).X)
    {m : α → ℕ} (A : ∀ a, Piece ((v a).D.ρ.stabilizer (x a)) (m a))
    (hp : ∀ a, (v a).D.ρ.Primitive) (hd : ∀ a, GI.Service.Dense (v a).D.ρ),
    Num Γ (fun a => (v a).n) →
    PermList Γ (fun a => (s a).map (v a).act) →
    Num Γ (fun a => ((v a).e (x a)).val) →
    PermList Γ (fun a => (A a).gens.map
      ((v a).act.comp ((v a).D.ρ.stabilizer (x a)).subtype)) →
    PermList Γ (fun a =>
      ((v a).D.densePiece (s a) (x a) (A a) (hs a) (hp a) (hd a)).gens.map (v a).act)

variable {α : Type} {Γ : Context α} (r : Recovery)
    (v : α → View) [∀ a, Nontrivial (v a).G]
    (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (hp : ∀ a, (v a).D.ρ.Primitive) (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))

include r hn hg

theorem on_miss (h : ∀ a, probe (v a) (s a) = none) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (hp a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (hp a)).gens.map (v a).act)) := by
  let x := fun a => point (v a)
  let A := fun a => returned (v a) (s a) (hs a) (hp a) (h a)
  have hd := fun a => dense (v a) (s a) (hs a) (hp a) (h a)
  have hr := stabilizer v s hs hp hn hg h
  have he : Relay Γ (fun a => some (smaller (v a) (s a) (hs a) (hp a) (h a)))
      (fun a => packed (((v a).D.densePiece (s a) (x a) (A a)
        (hs a) (hp a) (hd a)).gens.map (v a).act)) :=
    hr.map (fun ha => r v s hs x A hp hd hn hg (point_num v) ha)
  apply he.adjust
  · intro a
    rw [route,dite_eq_left (h a)]
    rfl
  intro a
  rw [miss _ _ _ _ (h a)]

theorem dispatch
    (ht : PermList Γ (fun a => (probe (v a) (s a)).toList.map (v a).act)) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (hp a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (hp a)).gens.map (v a).act)) := by
  let q := fun a => probe (v a) (s a) = none
  have test : Num Γ (fun a => bit (q a)) := by
    apply (bit_isZero ht.count).congr
    intro a
    simp [q]
  apply Relay.branch test
  · let i := @Subtype.val α q
    exact @on_miss _ _ r (v ∘ i) (fun a => inferInstanceAs (Nontrivial (v (i a)).G))
      (fun a => s (i a)) (fun a => hs (i a)) (fun a => hp (i a))
      (hn.reindex i) (hg.reindex i) Subtype.property
  let i := @Subtype.val α (fun a => ¬q a)
  exact @on_hit _ _ (v ∘ i) (fun a => inferInstanceAs (Nontrivial (v (i a)).G))
    (fun a => s (i a)) (fun a => hs (i a)) (fun a => hp (i a))
    (hn.reindex i) (hg.reindex i) (ht.reindex i) Subtype.property

end GI.RAM.First.Atom.Route.Primitive
