module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Scalar.Principal
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Restrict

@[expose] public section

/-!
# Zero and scalar terminal replies

Compute the derived subgroup on the same permutation base. Test the
displacements of all its listed generators. Vanishing chooses the
principal algorithm. A nonzero translation chooses the corrected
translation fiber.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra

namespace Scalar

section

variable (X : Job)

def derived := NormalList.derived X.N.π X.N.points X.N.gens 1

theorem derived_eq : listGroup (derived X) = commutator X.N.G :=
  (NormalList.derived_correct X.N.π X.N.points X.N.gens X.N.faithful X.N.full
    X.N.generated 1).trans (Subgroup.derivedSeries_one X.N.G)

def trivial (g : X.N.G) :=
  let _ := X.N.coords.decEq
  decide (X.x.f g = 0)

def corrections := Transport.full X.x.f X.N.gens
  (Transport.translationFiber X.N.coords X.N.π X.N.points X.x.f (derived X) (derived_eq X))
  X.x.target

theorem terminal_eq [s : X.N.action.Scalar] :
    (if bit ((derived X).all (trivial X) = true) = 1 then reply X.act (principal X)
      else reply X.act (corrections X)) =
      reply X.act (X.x.scalar s).answer := by
  change _ = reply X.act (X.N.action.scalarFiber X.N.π X.N.points X.N.gens X.N.generated
    X.N.coords X.N.faithful X.N.full X.x.f X.x.target)
  simp only [LinearRight.scalarFiber,LinearRight.fromDerived,bit_eq,derived]
  split
  next h =>
    split
    · rfl
    next hh => exact False.elim (hh h)
  next h =>
    split
    next hh => exact False.elim (h hh)
    · rfl

end

variable {α : Type} {Γ : Context α} {X : α → Job} (h : Input Γ X)

include h

theorem derived_gens :
    PermList Γ (fun a => (derived (X a)).map (X a).act) :=
  First.Affine.Chart.Locate.Subgroup.derived_word (fun a => (X a).view)
    (fun a => (X a).N.gens) (fun _ => 1) h.toData.degree h.toData.gens (Num.const _ _)

theorem trivial_num (ev : Evaluates) :
    Num Γ (fun a => bit ((derived (X a)).all (trivial (X a)) = true)) := by
  let s := fun a => derived (X a)
  let n := fun a => (s a).length
  let g := fun z : Σ a, Fin (n a) => (s z.1).get z.2
  have hs := derived_gens h
  have hn := Atom.Probe.count (l := s) (f := fun a => (X a).act) hs
  have ht := Atom.Probe.entries (l := s) (f := fun a => (X a).act) hs h.toData.degree
  have hw := ev.displacement (h.liftFin n) g ht
  have hz := Elimination.vanishes (Γ := Γ.bindFin n) (p := fun z => (X z.1).p)
    (V := fun z => (X z.1).N.V) (fun z => (X z.1).N.coords)
    (fun z => (X z.1).x.f (g z)) hw
  exact Selection.all s (fun a => trivial (X a)) hn
    (hz.congr fun _ => by simp only [trivial,decide_eq_true_eq]; rfl)

theorem corrections_word (ev : Evaluates) :
    Word Γ (fun a => reply (X a).act (corrections (X a))) :=
  Additive.fullWord (p := fun a => (X a).p) (V := fun a => (X a).N.V)
    (fun a => (X a).N.coords) (fun a => (X a).view) (fun a => (X a).x.f)
    (fun a => derived (X a)) (fun a => derived_eq (X a)) h.toData.prime h.toData.degree
    (derived_gens h) (h.displacements ev (fun a => derived (X a)) (derived_gens h))
    (fun a => (X a).N.gens) h.toData.gens h.offsets (fun a => (X a).x.target) h.goal

end Scalar

namespace Input

variable {α : Type} {Γ : Context α} {X : α → Job} (h : Input Γ X)

include h

theorem scalar (ev : Evaluates) (mul : Multiplicative.Available)
    (s : ∀ a, (X a).N.action.Scalar) :
    Word Γ (fun a => reply (X a).act ((X a).x.scalar (s a)).answer) := by
  let _ := s
  exact (Word.iteEq (Scalar.trivial_num h ev) (Num.const _ 1) (Scalar.principal_word h mul)
    (Scalar.corrections_word h ev)).congr fun a => Scalar.terminal_eq (X a)

theorem zero (hn : ∀ a, (X a).N.dimension = 0) :
    Word Γ (fun a => reply (X a).act ((X a).x.zero (hn a)).answer) := by
  apply ((Word.bit Γ true).append (Word.append h.toData.gens
    (Scan.Table.identity h.toData.degree))).congr
  intro a
  change _ = reply (X a).act (some ⟨(X a).N.gens,1⟩)
  simp only [reply, Option.map_some, GeneratorCoset.project, GI.Faithful.Payload.cosetCodec,
    Codec.pair, Codec.option, Codec.via, map_one]
  rfl

end Input
end GI.RAM.First.Quartic.Inflation.Solvable
