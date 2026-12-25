module

public import GIReduce.Bound.LogSquared.VectorEntry.Recursive
public import Isomorphism.LogSquared.GuardRAM.Entries

@[expose] public section

/-! # The auxiliary invariant required by the executable encoding -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.VectorEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track
universe i
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {X : Tariff.Auxiliary.{i}} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable {hd : 5 ≤ d} {a b m : ℕ}

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice
attribute [local instance] Task.finiteImage Task.typeDecidable Task.typeFintype

def stampedProbe (v : Principal.Packet R e hd) : Prop :=
  match v.question with
  | .preliminary b _ _ => Stages.ProbeValid v b
  | _ => True

def eligible (R : Frame j) (e : ℕ) (hd : 5 ≤ d) :
    (Stages.jobs R e hd (extra R e)).Job → Prop
  | .inl _ => True
  | .inr (.inl v) => v.item.task.Ordered ∧ stampedProbe v
  | .inr (.inr (.inl (v : Child R e))) => v.frame.points.Nodup
  | .inr (.inr (.inr a)) => a.parent.frame.points.Nodup ∧ a.gate

theorem permits :
    Permits (eligible R e hd)
      (((vectors R e).inl (fullAttachments R e)).trans Stages.remaining)
      (((vectors R e).inr (fullAttachments R e)).trans Stages.remaining) :=
  ⟨fun _ h => h, fun _ h g => ⟨h,g⟩⟩

abbrev closed {v : (Stages.jobs R e hd (extra R e)).Job}
    {go : Stages.At R e hd (extra R e) c l t v} (act : Wide.Action go work calls) :=
  ∀ f, Honest go f →
    Safe (Stages.jobs R e hd (extra R e)) (eligible R e hd) (.inr v) (act.visits f)

structure Correct (S : Stages.Services R e hd (extra R e) c l t a b m) : Prop where
  compare : ∀ (v : Principal.Packet R e hd) z x y h g, v.item.task.Ordered → closed (S.compare v z x y h g)
  probe : ∀ (v : Principal.Packet R e hd) z h g, v.item.task.Ordered → closed (S.probe v z h g)
  rest : ∀ v g, eligible R e hd (.inr (.inr v)) → closed (S.rest v g)

def Clean (U : Attached R e hd c l t work calls) : Prop :=
  ∀ v g f, Stages.Only (Stages.jobs R e hd (extra R e)) (.inr (.inr (.inr (.inr v))))
    ((U v g).visits f)

end GI.LogSquared.Wide.VectorEntry
end
