module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Assembly.Node

@[expose] public section

/-!
# Typed addresses for auxiliary subfamilies

An inclusion preserves the answer type and the structural label. It
can tighten the answer predicate or improve the mass bound. Ports
use only the recursive branch, so they also work for branches with
other kinds of ordinary nodes.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Tariff.Auxiliary

open GI.Tasks

universe i j l n p

structure Inclusion (A : Auxiliary.{i}) (X : Auxiliary.{j}) where
  place : A.Job → X.Job
  result : ∀ a, X.Reply (place a) = A.Reply a
  sound : ∀ a y, X.Good (place a) y → A.Good a (cast (result a) y)
  label : ∀ a, X.label (place a) = A.label a
  small : ∀ a, X.mass (place a) ≤ A.mass a

abbrev Ports (A : Auxiliary.{i}) (B : Branch.{n,p,0}) (z : B.Node) :=
  ∀ (a : A.Job) (m : ℕ), A.mass a ≤ m → Label.Step (A.label a) (B.label z) →
    B.Port z (A.Reply a) (A.Good a) m

variable {A : Auxiliary.{i}} {X : Auxiliary.{j}} {Y : Auxiliary.{l}}

def Inclusion.refl (A : Auxiliary.{i}) : A.Inclusion A where
  place := id
  result _ := rfl
  sound _ _ h := h
  label _ := rfl
  small _ := le_rfl

def Inclusion.trans (u : A.Inclusion X) (v : X.Inclusion Y) : A.Inclusion Y where
  place a := v.place (u.place a)
  result a := (v.result (u.place a)).trans (u.result a)
  sound a y h := by
    simpa only [cast_cast] using u.sound a _ (v.sound _ y h)
  label a := (v.label (u.place a)).trans (u.label a)
  small a := (v.small (u.place a)).trans (u.small a)

def Inclusion.restrict (u : A.Inclusion X) {B : Branch.{n,p,0}} {z : B.Node}
    (P : X.Ports B z) : A.Ports B z := by
  intro a m hm hs
  have step : Label.Step (X.label (u.place a)) (B.label z) := by rwa [u.label]
  let t := P (u.place a) m ((u.small a).trans hm) step
  exact
    { child := t.child
      result := t.result.trans (u.result a)
      sound := fun y h => by
        simpa only [cast_cast] using u.sound _ _ (t.sound y h)
      small := t.small }

variable {d : ℕ} {w : Internal d} {R : Frame w} {t : Tariff}

def Inclusion.ports (u : A.Inclusion X) (z : Node R t X) : A.Ports (family R t X) z := by
  apply u.restrict
  intro a m hm hs
  exact
    { child := ⟨Node.extra a,hs⟩
      result := rfl
      sound := fun _ h => h
      small := hm }

end GI.Faithful.Ordinary.Frame.Tariff.Auxiliary
