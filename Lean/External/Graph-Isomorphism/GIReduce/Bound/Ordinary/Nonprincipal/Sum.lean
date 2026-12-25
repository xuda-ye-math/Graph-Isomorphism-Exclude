module

public import GIReduce.Bound.Ordinary.Nonprincipal.Inclusion

@[expose] public section

/-!
# Sums of auxiliary task presentations

The two presentations can live in different universes. Both
inclusions carry their original answer, label and mass exactly.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Tariff.Auxiliary

universe i j

variable (A : Auxiliary.{i}) (X : Auxiliary.{j})

def sum : Auxiliary.{max i j} where
  Job := A.Job ⊕ X.Job
  Reply := Sum.elim A.Reply X.Reply
  Good
    | .inl a => A.Good a
    | .inr x => X.Good x
  label := Sum.elim A.label X.label
  mass := Sum.elim A.mass X.mass
  positive
    | .inl a => A.positive a
    | .inr x => X.positive x

def inl : A.Inclusion (A.sum X) where
  place := Sum.inl
  result _ := rfl
  sound _ _ h := h
  label _ := rfl
  small _ := le_rfl

def inr : X.Inclusion (A.sum X) where
  place := Sum.inr
  result _ := rfl
  sound _ _ h := h
  label _ := rfl
  small _ := le_rfl

end GI.Faithful.Ordinary.Frame.Tariff.Auxiliary
