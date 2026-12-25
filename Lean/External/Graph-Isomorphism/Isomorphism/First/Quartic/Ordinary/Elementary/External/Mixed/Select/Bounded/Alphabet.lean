module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Bounded.Power

@[expose] public section

/-!
# Greedy scans in an explicitly listed group

The normal scan tries a conjugacy class and tests properness. The
Sylow scan tries a single generator and tests the subgroup order.
Both prepend accepted extensions in the original list order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Bounded

structure Alphabet where
  H : Type
  [group : Group H]
  [finite : Fintype H]
  [dec : DecidableEq H]
  [nontrivial : Nontrivial H]
  xs : List H
  n : ℕ
  u : H →* Perm n
  injective : Function.Injective u

namespace Alphabet

attribute [instance] group finite dec nontrivial

variable (a : Alphabet)

abbrev size := Fintype.card a.H
abbrev p := a.size.minFac
theorem prime : a.p.Prime := Nat.minFac_prime (Fintype.one_lt_card.ne')

def grow (normal : Bool) (x : a.H) :=
  if normal then Selection.Scan.conjugates a.xs x else [x]

def check (normal : Bool) (l : List a.H) :=
  if normal then Selection.proper l else Selection.Scan.power a.p l

def state (normal : Bool) (k : ℕ) :=
  Selection.Scan.run (a.grow normal) (a.check normal) (a.xs.take k) []

def trial (normal : Bool) (j : Fin a.xs.length) :=
  a.grow normal (a.xs.get j) ++ a.state normal j.val

theorem append (grow : a.H → List a.H) (test : List a.H → Bool)
    (xs ys l : List a.H) :
    Selection.Scan.run grow test (xs ++ ys) l =
      Selection.Scan.run grow test ys (Selection.Scan.run grow test xs l) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,Selection.Scan.run,Selection.Scan.run,ih]

theorem step (normal : Bool) (j : Fin a.xs.length) :
    a.state normal (j.val+1) = if a.check normal (a.trial normal j) then a.trial normal j
      else a.state normal j.val := by
  rw [state,List.take_succ_eq_append_getElem j.isLt,a.append]
  rfl

theorem bound (normal : Bool) (k : ℕ) :
    (a.state normal k).length ≤ a.xs.length * (a.xs.length + 1) := by
  have hl : ∀ x, (a.grow normal x).length ≤ a.xs.length+1 := by
    intro x
    cases normal <;> simp [grow,Selection.Scan.conjugates]
  apply (Selection.Scan.length _ _ _ _ _ hl).trans
  rw [List.length_nil,Nat.add_zero]
  exact Nat.mul_le_mul_right _ (by rw [List.length_take]; exact min_le_right _ _)

theorem normal :
    a.state true a.xs.length = Selection.Scan.seek a.xs := by
  rw [state,List.take_length]
  rfl

theorem sylow :
    a.state false a.xs.length = Selection.Scan.pgens a.p a.xs := by
  rw [state,List.take_length]
  rfl

end Alphabet

variable {α β : Type} {Γ : Formula.Context α} {a : α → Alphabet}

structure Listed (Γ : Formula.Context α) (a : α → Alphabet) : Prop where
  degree : Num Γ (fun i => (a i).n)
  size : Num Γ (fun i => (a i).size)
  source : PermList Γ (fun i => (a i).xs.map (a i).u)

namespace Listed

variable (h : Listed Γ a)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) : Listed Δ (fun z => a (e z)) :=
  ⟨h.degree.pull e r he,h.size.pull e r he,Word.pull h.source e r he⟩

theorem count : Num Γ (fun i => (a i).xs.length) :=
  Atom.Probe.count (l := fun i => (a i).xs) (f := fun i => (a i).u) h.source

theorem prime : Num Γ (fun i => (a i).p) := Atom.Prime.factor h.size (fun _ => Fintype.card_pos)

theorem elements (l : ∀ i, List (a i).H)
    (hl : PermList Γ (fun i => (l i).map (a i).u)) :
    PermList Γ (fun i => (Selection.elements (l i)).map (a i).u) := by
  apply Seed.stages (fun i => regular (a i).H) (fun _ => 1) (fun i => (a i).u) l
    h.degree h.size hl (fun _ => Sift.orbitReps_length _ _ _)
  intro β Δ e r he g k hg hk
  have hn := h.degree.pull (Δ := Δ) e r he
  apply (bit_isZero (hg.distance_num hk hn)).congr
  intro z
  change _ = bit (1 * g z = 1 * k z)
  rw [one_mul,one_mul,Scan.distance_eq,(a _).injective.eq_iff]

end Listed
end Bounded
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

