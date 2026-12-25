module

public import GIMachine.Quartic.Affine.Short.Shrink
public import Isomorphism.First.Caller.Resolve.Numbered
public import Isomorphism.Quartic.Affine.Short.Interface

@[expose] public section

/-!
# Exact numbered input and output of the direct intersection service

The faithful action of the ambient symmetric group is the identity.
Compressing its swap stream and both cosets gives exactly the payload
expected by the direct solver. The visible reply therefore already
has the representatives and ordered generators of the lifted answer.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.ShortDomain

open Formula GI.Faithful GI.Vector.Affine

variable {n : ℕ} (s t : GeneratorCoset (Perm n))

theorem projected (a : GeneratorCoset (Perm n)) :
    a.project (Short.ambient n).action = a := by
  change GeneratorCoset.mk (a.generators.map id) a.rep = a
  rw [List.map_id]

theorem request :
    (Short.query s t).payload.encode = Compress.target (Tables.swaps n) s t := by
  have he (xs : List (Perm n)) : xs.map (Short.ambient n).action = xs := List.map_id _
  rw [Short.query,Numbered.visible_request,he,he,he]
  rfl

theorem recover (r : (Short.query s t).Reply) :
    (Short.query s t).encodeReply r = Meet.tag ((Short.ambient n).recover r) := by
  have h := (Short.ambient n).visible_reply s t r
  apply h.symm.trans
  unfold Meet.tag
  cases (Short.ambient n).recover r with
  | none => rfl
  | some a => rw [Option.map_some,projected]

variable {α : Type} {Γ : Context α} {b : ℕ} (z : α → Descent.Intersection b)

theorem build (h : Word Γ (fun a => (z a).input)) :
    Word Γ (fun a => (Short.query (z a).s (z a).t).payload.encode) :=
  (prepare (fun a => (z a).s) (fun a => (z a).t) h).congr
    fun a => (request (z a).s (z a).t).symm

end GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
