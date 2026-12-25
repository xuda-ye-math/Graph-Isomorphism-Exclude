module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Residual.Kernels
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# A visible top action for every ordinary call

A frame need not be determined by its ownership map and kernel
registers. Transmit its top degree and the ordered images of the
cover generators before the register packet. The hard expansion
also receives one enumeration reserve at its root.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u

variable {d e : ℕ} {j : Internal d} {R : Frame j} {c : Rules} {X : Tariff.Auxiliary.{u}}

def topData (F : Frame j) : Bits :=
  Codec.nat.put F.degree ++ (Codec.permutation F.degree).list.put (j.cover.generators.map F.top)

def visiblePacket (F : Frame j) := Driver.frame (topData F) ++ packet F

def regularVisible (R : Frame j) (y : Mixed.Ticket R e) :=
  Codec.nat.put j.measure ++ visiblePacket y.frame

def initialVisible (R : Frame j) :=
  false :: (Codec.nat.put j.measure ++ visiblePacket R)

def AuxWire.visible (A : AuxWire X) (R : Frame j) (e : ℕ) (c : Rules) :
    Wire (Mixed.family R e X) (fun z : R.Request c => z.val.Reply) :=
  { A.wire R e c with input := fun
    | .inl y => false :: regularVisible R y
    | .inr z => true :: A.input z }

namespace Kernels

variable (K : Kernels) (A : AuxWire X)
    (P : (Mixed.family R e X).Program (fun z : R.Request c => z.val.Reply))
    (f : ∀ z : R.Request c, z.val.Reply) (he : R.Exact) (hm : 0 < R.taskMass)

def credit := limit P f he hm + GI.Enumeration.workScale d

def Visible (m : ℕ) : Prop :=
  ∀ N, credit P f he hm ≤ N →
    (∀ y : Mixed.Ticket R e, Reach P f (root R e X he hm) (.inl y) →
      (A.visible R e c).Local P f (.inl y) m d K.ordinary (regularVisible R y) (K.A * N ^ K.b)) ∧
    (∀ z : X.Job, Reach P f (root R e X he hm) (.inr z) →
      (A.visible R e c).Local P f (.inr z) m d K.extra (A.input z) (K.C * N ^ K.t))

theorem visible_execute {m : ℕ} (h : K.Visible A P f he hm m) :
    (A.visible R e c).Executes P f (root R e X he hm) m d K.code
      (K.factor * (credit P f he hm) ^ K.power) := by
  let N := credit P f he hm
  obtain ⟨ord,aux⟩ := h N le_rfl
  obtain ⟨ho,ha⟩ := K.prices N (by unfold N credit limit; omega)
  apply Wire.execute
  intro x hx
  cases x with
  | inl y =>
    exact Wire.Local.selected (b := false) (regular := K.ordinary)
      (auxiliary := K.extra) (ord y hx) ho
  | inr z =>
    exact Wire.Local.selected (b := true) (regular := K.ordinary)
      (auxiliary := K.extra) (aux z hx) ha

end Kernels

end GI.Quartic.OrdinaryRAM
