module

public import GIMachine.First.Atom.Grow.Closure

@[expose] public section

/-!
# The last nontrivial derived subgroup as a bounded iteration

A pass which would reach the trivial subgroup leaves the list untouched.
All later passes have the same outcome. Final compression then agrees
with the short-circuiting domain search, including its generator order.
-/

noncomputable section

namespace GI.RAM.First.Atom.Grow

open Formula GI.Service Image
open GI.Faithful (Perm)

variable {b : ℕ}

def step (s l : List (Perm b)) :=
  let t := bracket s l
  if Service.trivial t then l else t

def descent (s l : List (Perm b)) (k : ℕ) :=
  compressGenerators ((step s)^[k] l)

theorem step_fixed (s l : List (Perm b)) (h : Service.trivial (bracket s l)) (k : ℕ) :
    (step s)^[k] l = l :=
  Function.iterate_fixed (show step s l = l by rw [step, ite_eq_left h]) k

theorem stages_bound (s l : List (Perm b)) (k : ℕ) :
    ((Codec.permutation b).list.put ((step s)^[k] l)).length ≤
      ((Codec.permutation b).list.put l).length + capacity b := by
  induction k with
  | zero => exact Nat.le_add_right _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply', step]
    split
    · exact ih
    · exact (passes_bound _ _ _).trans (Nat.le_add_left _ _)

section Map

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (f : G →* Perm b) (hf : Function.Injective f)
    (hb : Fintype.card X = b) (s : List G) (hs : listGroup s = ⊤)

include hf hb in
theorem descend_map (k : ℕ) (l : List G) (hN : (listGroup l).Normal)
    (hsol : Group.IsSolvable (listGroup l)) (hne : listGroup l ≠ ⊥)
    (hc : Nat.card (listGroup l) ≤ 2 ^ k) :
    (D.descend s hs k l hN hsol hne hc).gens.map f =
      descent (s.map f) (l.map f) k := by
  induction k generalizing l with
  | zero =>
    have : Finite G := Finite.of_injective _ D.faithful
    exact False.elim (((listGroup l).one_lt_card_iff_ne_bot.mpr hne).not_ge hc)
  | succ k ih =>
    have htest : Service.trivial (bracket (s.map f) (l.map f)) =
        Service.trivial (NormalList.bracket D.ρ D.points s l l) := by
      rw [← bracket_map D f hf hb, trivial_map f hf]
    rw [Domain.descend]
    split
    · next h =>
      rw [descent, step_fixed _ _ (htest.symm ▸ h)]
      exact reduce_map D f hf l
    · next h =>
      rw [ih, bracket_map D f hf hb]
      unfold descent
      rw [Function.iterate_succ_apply, step]
      rw [htest, ite_eq_right h]

end Map

section Formula

variable {α : Type} {Γ : Context α} {b k : α → ℕ}
    {s l : (a : α) → List (Perm (b a))}

theorem step_word (hs : PermList Γ s) (hl : PermList Γ l) (hb : Num Γ b) :
    PermList Γ (fun a => step (s a) (l a)) :=
  let ht := bracket_word hs hl hb
  test hl ht (isTrivial ht hb)

theorem stages_word (hs : PermList Γ s) (hl : PermList Γ l) (hb : Num Γ b) (hk : Num Γ k) :
    PermList Γ (fun a => (step (s a))^[k a] (l a)) := by
  let v := fun a i => (Codec.permutation (b a)).list.put ((step (s a))^[i] (l a))
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have hcur : PermList Δ (fun z => (step (s z.1))^[z.2] (l z.1)) := Word.input Δ none
  have hx : PermList Δ (fun z => s z.1) := Word.pull hs Prod.fst some (fun _ _ => rfl)
  have hm : Num Δ (fun z => b z.1) := hb.pull Prod.fst some (fun _ _ => rfl)
  have q := hb.mul hb
  have w := hb.add (Num.const _ 1)
  have size := (Word.length hl).add ((q.add (Num.const _ 1)).add (q.mul (w.mul w)))
  apply Word.iterate (v := v) hl hk _ size (fun a i _ => stages_bound (s a) (l a) i)
  apply Word.congr (step_word hx hcur hm)
  intro z
  unfold v
  rw [Function.iterate_succ_apply']

theorem descent_word (hs : PermList Γ s) (hl : PermList Γ l) (hb : Num Γ b) (hk : Num Γ k) :
    PermList Γ (fun a => descent (s a) (l a) (k a)) :=
  (stages_word hs hl hb hk).compressed hb

end Formula

end GI.RAM.First.Atom.Grow
