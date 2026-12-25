module

public import GIMachine.First.Factor.Transport.Rebuild
public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Atom.Pointwise.Roster
public import GIReduce.Table.Fixed.First

@[expose] public section

/-!
# A faithful pair of permutation columns

The row action can have a kernel in the original group. The paired
domain keeps every visible generator. Its numbering puts the faithful
source first, whereas its sifting order starts on the row domain.
-/

noncomputable section

namespace GI.RAM.First.Factor

open GI.Faithful GI.Tables

abbrev Column (s b : ℕ) := Perm s × Perm b

def action (s b : ℕ) : RightAction (Column s b) (Fin s ⊕ Fin b) :=
  Paired.action (RightAction.ofPerm (MonoidHom.id (Perm s)))
    (RightAction.ofPerm (MonoidHom.id (Perm b)))

variable {s b : ℕ}

theorem at_source (z : Column s b) (i : Fin s) :
    (action s b).toPerm z (.inl i) = .inl (z.1 i) := by
  rw [RightAction.toPerm_apply]
  change Sum.inl ((z.1⁻¹)⁻¹ i) = _
  rw [inv_inv]

theorem at_target (z : Column s b) (j : Fin b) :
    (action s b).toPerm z (.inr j) = .inr (z.2 j) := by
  rw [RightAction.toPerm_apply]
  change Sum.inr ((z.2⁻¹)⁻¹ j) = _
  rw [inv_inv]

theorem faithful (s b : ℕ) : Function.Injective (action s b).toPerm := by
  intro u w e
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact Sum.inl.inj ((at_source u i).symm.trans ((congrArg (fun p : Equiv.Perm
      (Fin s ⊕ Fin b) => p (.inl i)) e).trans (at_source w i)))
  · apply Equiv.ext
    intro j
    exact Sum.inr.inj ((at_target u j).symm.trans ((congrArg (fun p : Equiv.Perm
      (Fin s ⊕ Fin b) => p (.inr j)) e).trans (at_target w j)))

abbrev view (s b : ℕ) : Atom.View where
  G := Column s b
  X := Fin s ⊕ Fin b
  D :=
    { ρ := action s b
      faithful := faithful s b
      points := (List.finRange (s+b)).map finSumFinEquiv.symm
      covers := fun x => List.mem_map.mpr
        ⟨finSumFinEquiv x,List.mem_finRange _,finSumFinEquiv.symm_apply_apply _⟩
      nodup := (List.nodup_finRange _).map finSumFinEquiv.symm.injective }
  n := s+b
  e := finSumFinEquiv
  order := by simp [List.map_map,Function.comp_def]

abbrev encodeColumn (s b : ℕ) : Column s b →* Perm (s+b) := (view s b).act

theorem left (z : Column s b) (i : Fin s) :
    encodeColumn s b z (Fin.castAdd b i) = Fin.castAdd b (z.1 i) := by
  have h := (view s b).agrees z (.inl i)
  change _ = finSumFinEquiv ((action s b).toPerm z (.inl i)) at h
  rw [at_source] at h
  exact h

theorem right (z : Column s b) (j : Fin b) :
    encodeColumn s b z (Fin.natAdd s j) = Fin.natAdd s (z.2 j) := by
  have h := (view s b).agrees z (.inr j)
  change _ = finSumFinEquiv ((action s b).toPerm z (.inr j)) at h
  rw [at_target] at h
  exact h

abbrev initial (s b : ℕ) : List (Fin s ⊕ Fin b) := (List.finRange b).map Sum.inr
abbrev rest (s b : ℕ) : List (Fin s ⊕ Fin b) := (List.finRange s).map Sum.inl

def kernel (xs : Columns s b) : Columns s b :=
  Sift.fastPointwise (action s b) (initial s b) (rest s b) xs

def lift (xs : Columns s b) (y : Perm b) : Column s b :=
  Sift.recover (action s b) (initial s b) (rest s b) xs (1,y)

def full (xs : Columns s b) (ys : List (Perm b)) :=
  ys.map (lift xs) ++ kernel xs

def generators (xs : Columns s b) (ys : List (Perm b)) :=
  compressGenerators (full xs ys)

end GI.RAM.First.Factor
