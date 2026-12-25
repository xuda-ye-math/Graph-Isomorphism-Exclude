module

public import GIReduce.Graph.PayloadReply

@[expose] public section

/-!
# Requests with prescribed numberings

The interface uses a classical enumeration of each carrier. The caller
may instead put its own vertex and flag numbers on the wire. The
permutations below change only the proof annotation on the call. Their
computation is not required at run time.
-/

noncomputable section

namespace GI.Graph

variable {d : ℕ} {q : Request d}

/-- Choose the numbers used in both columns of a generator table. -/
structure Numbering (q : Request d) where
  first : q.P ≃ Fin (Nat.card q.P)
  second : q.X ≃ Fin (Nat.card q.X)

namespace Numbering

variable (e : Numbering q)

def paired : q.A →* PermPair (Nat.card q.P) (Nat.card q.X) :=
  (e.first.permCongrHom.toMonoidHom.comp q.faithful).prod
    (e.second.permCongrHom.toMonoidHom.comp q.action.toPerm)

def colors : Fin (Nat.card q.X) → ℕ := q.string ∘ e.second.symm

def payload : Payload :=
  ⟨Nat.card q.P, Nat.card q.X, q.generators.elems.map e.paired, e.colors⟩

def changeLabels {X : Type} [Finite X] (f : X ≃ Fin (Nat.card X)) : Equiv.Perm X :=
  f.trans (Finite.equivFin X).symm

def onPositions : RightAction q.A q.X where
  act x g := changeLabels e.second (q.action.act ((changeLabels e.second).symm x) g)
  act_one x := by simp
  act_mul x g h := by simp [RightAction.act_mul]

/-- The abstract request still uses the same group and generator list. -/
def request : Request d where
  A := q.A
  classBound := q.classBound
  generators := q.generators
  P := q.P
  faithful := (changeLabels e.first).permCongrHom.toMonoidHom.comp q.faithful
  injective := (changeLabels e.first).permCongrHom.injective.comp q.injective
  X := q.X
  action := e.onPositions
  string := q.string ∘ (changeLabels e.second).symm

theorem request_paired (g : q.A) : e.request.paired g = e.paired g := by
  apply Prod.ext
  · apply Equiv.ext
    intro i
    change Fin (Nat.card q.P) at i
    let f := Finite.equivFin q.P
    change f (f.symm (e.first (q.faithful g (e.first.symm (f (f.symm i)))))) =
      e.first (q.faithful g (e.first.symm i))
    rw [f.apply_symm_apply, f.apply_symm_apply]
  · apply Equiv.ext
    intro i
    change Fin (Nat.card q.X) at i
    let f := Finite.equivFin q.X
    change f (f.symm (e.second (q.action.toPerm g (e.second.symm (f (f.symm i)))))) =
      e.second (q.action.toPerm g (e.second.symm i))
    rw [f.apply_symm_apply, f.apply_symm_apply]

theorem request_colors (i : Fin (Nat.card q.X)) : e.request.colors i = e.colors i := by
  let f := Finite.equivFin q.X
  change q.string (e.second.symm (f (f.symm i))) = q.string (e.second.symm i)
  rw [Equiv.apply_symm_apply]

theorem request_payload : e.request.payload = e.payload := by
  have h : e.request.paired = e.paired := MonoidHom.ext e.request_paired
  have c : e.request.colors = e.colors := funext e.request_colors
  unfold Request.payload payload
  rw [h, c]
  rfl

theorem request_fits {w : ℕ} : Fits w e.request ↔ Fits w q := by
  constructor
  · intro h
    refine ⟨h.degree, h.positions, h.listLength, fun i => ?_⟩
    have hi := h.color (changeLabels e.second i)
    change q.string ((changeLabels e.second).symm (changeLabels e.second i)) ≤ w at hi
    rwa [Equiv.symm_apply_apply] at hi
  · intro h
    exact ⟨h.degree, h.positions, h.listLength, fun i => h.color _⟩

theorem request_stabilizer :
    e.request.action.colorStabilizer e.request.string = q.action.colorStabilizer q.string := by
  apply Subgroup.ext
  intro g
  let a := changeLabels e.second
  change (∀ i, q.string (a.symm i) = q.string (a.symm (a (q.action.act (a.symm i) g)))) ↔ _
  simp only [Equiv.symm_apply_apply]
  exact (a.symm.surjective.forall (p := fun i => q.string i = q.string (q.action.act i g))).symm

end Numbering

end GI.Graph
