module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Scalar.Solve
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Additive.Fiber
public import GIMachine.Quartic.Solvable.Selection.Pick

@[expose] public section

/-!
# Exact principal affine transport

Test the linear part of each listed generator against the identity.
The first positive test selects its scalar preimage problem. If no
test succeeds, use the additive preimage of the original target.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scalar

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra
open scoped IsMulCommutative

section

variable (X : Job)

def target (g : X.N.G) := (X.N.action.act g - 1) X.x.target + X.x.f g

def additive := Transport.additiveFiber X.N.coords X.N.π X.N.points X.N.gens X.x.f X.x.target

variable [X.N.action.Scalar]

def test (g : X.N.G) :=
  let _ := (chart X.toFrame).decEq
  decide (X.N.action.character g ≠ 1)

def principal :=
  let _ := X.N.coords.decEq
  let _ := (chart X.toFrame).decEq
  X.N.action.principal X.N.π X.N.points X.N.gens X.N.coords (chart X.toFrame)
    X.x.f X.x.target

theorem principal_eq :
    (((X.N.gens.find? (test X)).map (fun g => reply X.act
      (fiber X.toFrame (X.x.f g) (target X g)))).getD (reply X.act (additive X))) =
      reply X.act (principal X) := by
  simp only [principal,LinearRight.principal]
  split
  next he =>
    rw [show X.N.gens.find? (test X) = none from he]
    rfl
  next g he =>
    rw [show X.N.gens.find? (test X) = some g from he]
    rfl

end

variable {α : Type} {Γ : Context α} {X : α → Job} (h : Input Γ X)

include h

theorem additive_word : Word Γ (fun a => reply (X a).act (additive (X a))) :=
  Additive.fiber (p := fun a => (X a).p) (V := fun a => (X a).N.V)
    (fun a => (X a).N.coords) (fun a => (X a).view) (fun a => (X a).N.gens)
    (fun a => (X a).x.f) h.toData.prime h.toData.degree h.toData.gens h.offsets
    (fun a => (X a).x.target) h.goal

theorem target_word (i : ∀ a, Fin (X a).N.gens.length) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => (X a).row (target (X a) ((X a).N.gens.get (i a)))) := by
  let g := fun a => (X a).N.gens.get (i a)
  let p := fun a => (X a).p
  let V := fun a => (X a).N.V
  let c := fun a => (X a).N.coords
  let x := fun a => (X a).x.target
  let y := fun a => (X a).N.action.act (g a) (x a)
  let z := fun a => (X a).x.f (g a)
  have hy := Operators.eval (p := p) (V := V) (W := V)
    c (fun a => (c a).tests) (fun a => (X a).N.action.act (g a)) x
    h.toData.prime h.toData.width h.toData.width h.toData.basis (h.toData.actionAt i hi) h.goal
  have hd := Elimination.sub_row (p := p) (V := V)
    (ds := fun a => (c a).tests) (x := x) (y := z) h.toData.prime h.goal (h.offsetAt i hi)
  apply (Elimination.sub_row (p := p) (V := V)
    (ds := fun a => (c a).tests) (x := y) (y := fun a => x a - z a) h.toData.prime hy hd).congr
  intro a
  change (X a).row (y a - (x a - z a)) = (X a).row (y a - x a + z a)
  rw [sub_sub_eq_add_sub,sub_add_eq_add_sub]

variable [∀ a, (X a).N.action.Scalar]

theorem tests :
    Num (Γ.bindFin fun a => (X a).N.gens.length)
      (fun z => bit (test (X z.1) ((X z.1).N.gens.get z.2) = true)) := by
  let n := fun a => (X a).N.gens.length
  let u := (units h.toData).liftFin n
  have hc := u.compare (fun z => (X z.1).N.action.character ((X z.1).N.gens.get z.2))
    (fun _ => 1) (characters h.toData) u.one
  apply (bit_not hc).congr
  intro z
  simp only [test,decide_eq_true_eq]

theorem principal_word (mul : Multiplicative.Available) :
    Word Γ (fun a => reply (X a).act (principal (X a))) := by
  let n := fun a => (X a).N.gens.length
  let g := fun z : Σ a, Fin (n a) => (X z.1).N.gens.get z.2
  have hz := fiber_word (h.liftFin n).toData mul
    (fun z => (X z.1).x.f (g z)) (fun z => target (X z.1) (g z))
    ((h.liftFin n).offsetAt Sigma.snd (Num.finIndex Γ n))
    (target_word (h.liftFin n) Sigma.snd (Num.finIndex Γ n))
  apply (Selection.pick (fun a => (X a).N.gens) (fun a => test (X a))
    (fun a k => reply (X a).act (fiber (X a).toFrame ((X a).x.f k) (target (X a) k)))
    h.toData.count (tests h) hz (additive_word h)).congr
  exact fun a => principal_eq (X a)

end GI.RAM.First.Quartic.Inflation.Solvable.Scalar
