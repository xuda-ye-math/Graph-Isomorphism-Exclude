module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Read
public import GIMachine.Quartic.Affine.Operators.Product
public import GIMachine.Quartic.Solvable.Multiplicative.Data
public import GIMachine.Quartic.Solvable.Inspect.Compare

@[expose] public section

/-!
# Multiplication in the operator algebra of a solvable frame

A unit is stored by its values on the ordered spanning vectors, tested
by the supplied separating forms. Inverses need no extra entries.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Scalar

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra
open scoped IsMulCommutative

abbrev chart (F : Frame) := F.N.action.opCoordinates F.N.gens F.N.coords F.N.generated

abbrev encode (F : Frame) (x : F.N.action.operatorsˣ) :=
  Elimination.row (chart F).tests x.val

variable {α : Type} {Γ : Context α} {F : α → Frame} (h : Data Γ F)

include h

theorem width : Num Γ (fun a => (chart (F a)).tests.length) :=
  (h.span.mul h.width).congr fun a =>
    ((F a).N.action.opTests_length (F a).N.coords).symm

theorem units : Multiplicative.Data Γ (fun a => (F a).N.action.operatorsˣ)
    (fun a => encode (F a)) := by
  refine ⟨?_,?_,?_,?_⟩
  · let n := fun a => (chart (F a)).tests.length
    have hn := width h
    refine ⟨fun a => n a + 1 + n a * (F a).p,
      (hn.add (Num.const _ 1)).add (hn.mul h.prime),?_⟩
    intro a x
    exact Coeff.vector_length (chart (F a)).tests (fun f => f x.val)
  · exact Operators.identity (p := fun a => (F a).p) (G := fun a => (F a).N.G)
      (V := fun a => (F a).N.V) (fun a => (F a).N.action) (fun a => (F a).N.coords)
      h.width h.basis
  · intro β Δ e inc x y hx hy
    exact Operators.product (p := fun b => (F (e b)).p) (G := fun b => (F (e b)).N.G)
      (V := fun b => (F (e b)).N.V) (fun b => (F (e b)).N.action)
      (fun b => (F (e b)).N.coords) (fun b => (x b).val) (fun b => (y b).val)
      (h.prime.weaken inc) (h.width.weaken inc) (h.basis.weaken inc) hx hy
  · intro β Δ e _ x y hx hy
    apply (GI.RAM.Quartic.Inspect.equal (p := fun b => (F (e b)).p)
      (V := fun b => (F (e b)).N.action.operators) (fun b => chart (F (e b)))
      (fun b => (x b).val) (fun b => (y b).val) hx hy).congr
    intro b
    exact congrArg bit (propext Units.ext_iff.symm)

variable [∀ a, (F a).N.action.Scalar]

theorem characters :
    Word (Γ.bindFin fun a => (F a).N.gens.length)
      (fun z => encode (F z.1) ((F z.1).N.action.character ((F z.1).N.gens.get z.2))) := by
  let n := fun a => (F a).N.gens.length
  let g := fun z : Σ a, Fin (n a) => (F z.1).N.gens.get z.2
  exact Operators.pack (Γ := Γ.bindFin n) (p := fun z => (F z.1).p)
    (G := fun z => (F z.1).N.G) (V := fun z => (F z.1).N.V)
    (fun z => (F z.1).N.action) (fun z => (F z.1).N.coords)
    (fun z => (F z.1).N.action.element (g z)) (h.width.liftFin n)
    ((h.liftFin n).actionAt Sigma.snd (Num.finIndex Γ n))

theorem pull (mul : Multiplicative.Available)
    (x : ∀ a, (F a).N.action.operatorsˣ) (hx : Word Γ (fun a => encode (F a) (x a))) :
    Word Γ (fun a =>
      let _ := (chart (F a)).decEq
      reply (F a).act ((F a).N.action.pullPower (F a).N.π (F a).N.points (F a).N.gens (x a) 1)) := by
  let de : ∀ a, DecidableEq (F a).N.action.operators := fun a => (chart (F a)).decEq
  apply (mul (fun a => (F a).view) (fun a => (F a).N.gens)
    (fun a => (F a).N.action.operatorsˣ) (fun a => (F a).N.action.character)
    x (fun a => encode (F a)) (units h) h.degree h.gens (characters h) hx).congr
  intro a
  simp only [LinearRight.pullPower,pow_one]

end GI.RAM.First.Quartic.Inflation.Solvable.Scalar
