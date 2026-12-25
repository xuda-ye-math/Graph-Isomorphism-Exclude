module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Path

@[expose] public section

/-!
# The unique exposed question of an issued row request

On the actual path the translation test always succeeds. A projected
wreath answer passes through the diagonal decoder before it is used.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Tables.Fixed GI.Tables.Fixed.Quartic

namespace Channel

variable (x : Channel)

variable (h : x.sound) (q : x.Request) (active : x.inner.session.used x.inner.plan q)

abbrev Single := q.val.problem.q ≤ x.d ∧ q.val.extra.degree = 0

include h active in
theorem single : x.Single q := x.fits h _ active

abbrev uncompressed := Translate.single (n := x.n) (r := Row.Enumeration.publicRates 0)
  q.val (x.single h q active)

abbrev visible := x.sent (x.uncompressed h q active)

theorem expand_eq :
    x.expand q = .charge (q.val.measure x.R ^ Translate.Enumeration.fee (Row.Enumeration.publicRates 0))
      (.ask (x.uncompressed h q active) fun z => .done (Translate.Enumeration.read x.R q.val z)) := by
  unfold expand Translate.Enumeration.convert
  rw [dite_eq_left (x.single h q active)]

theorem exposed : x.reached (x.visible h q active) := by
  rw [reached,x.path_eq,x.path_inner]
  refine List.mem_map_of_mem (f := x.sent) (List.mem_flatMap.mpr ⟨q,active,?_⟩)
  rw [x.expand_eq h q active]
  exact List.mem_cons_self

theorem script_eq :
    x.inner.script q = x.script (x.visible h q active) := by
  change ((x.expand q).requests x.service).flatMap (fun w => x.script (x.sent w)) = _
  rw [x.expand_eq h q active]
  exact List.append_nil _

theorem response_eq :
    x.inner.session.response q = q.val.problem.response (addAuxiliary x.R q.val.extra)
      (Translate.Enumeration.read x.R q.val (x.f (x.visible h q active))) := by
  change q.val.problem.response (addAuxiliary x.R q.val.extra)
    ((x.expand q).run x.service) = _
  rw [x.expand_eq h q active]
  rfl

theorem question_eq :
    x.question (x.visible h q active) =
      (Ordinary.Table.request x.R q.val).encode := rfl

end Channel

end GI.Quartic.TableRAM.Lifted
