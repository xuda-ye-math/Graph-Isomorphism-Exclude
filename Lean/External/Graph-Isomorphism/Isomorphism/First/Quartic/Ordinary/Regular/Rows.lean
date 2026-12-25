module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Format

@[expose] public section

/-!
# Row questions and answers on the original pair of covers

The row question consists of the measured ordinary frame and the
ordered pair coset. In the answer each coordinate lies in the
restricted source subgroup. Both projections to the original cover
are injective, so the wire loses neither the offset nor the order of
the generators.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Rows

variable {G : Type} {n : ℕ}

def code (n : ℕ) :=
  let p := (Codec.permutation n).pair (Codec.permutation n)
  p.list.pair p

def data (ρ : G → Perm n) (z : G × G) := (ρ z.1, ρ z.2)

def value (ρ : G → Perm n) (p : GeneratorCoset (G × G)) :=
  (p.generators.map (data ρ),data ρ p.rep)

theorem data_injective {ρ : G → Perm n} (h : Function.Injective ρ) :
    Function.Injective (data ρ) :=
  fun _ _ e => Prod.ext (h (congrArg Prod.fst e)) (h (congrArg Prod.snd e))

theorem value_injective {ρ : G → Perm n} (h : Function.Injective ρ) :
    Function.Injective (value ρ) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ e
  have hl : p = q :=
    (List.map_injective_iff.mpr (data_injective h)) (congrArg Prod.fst e)
  have hr : x = y := data_injective h (congrArg Prod.snd e)
  rw [hl,hr]

variable {d : ℕ} {u : Internal d} {F : Frame u} {b : Bool}
    (measure : ℕ) (s : F.Stage b) (w : GeneratorCoset (u.cover.group × u.cover.group))

def input (F : Frame u) :=
  Driver.frame (Codec.nat.put measure ++ packet F) ++
    (code u.degree).put (value u.cover.group.subtype w)

def reply (z : (Stage.Job.rows (s := s) w).Reply) :=
  (code u.degree).option.put (z.map (value fun g : s.G w => g.val.val))

def payload : Payload (Stage.Job.rows (s := s) w).Reply :=
  ⟨input measure w F,reply s w⟩

theorem input_injective (F : Frame u) :
    Function.Injective (fun w => input measure w F) := by
  intro p q e
  exact value_injective u.cover.group.subtype_injective
    ((code u.degree).injective (List.append_cancel_left e))

theorem reply_injective : Function.Injective (reply s w) := by
  intro p q e
  have h := (code u.degree).option.injective e
  have hi : Function.Injective (fun g : s.G w => g.val.val) :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  cases p with
  | none => cases q <;> first | rfl | cases h
  | some p =>
    cases q with
    | none => cases h
    | some q => exact congrArg some (value_injective hi (Option.some.inj h))

end Rows

end GI.Quartic.OrdinaryRAM.Regular

