module

public import GIReduce.Graph.Controller.Numbering

@[expose] public section

/-!
# Decoding the actual generators selected by the solver

The stabilizer is unchanged by a change of labels. No equivariance of
the solver's lists, order or multiplicities is needed.
-/

noncomputable section

namespace GI.Graph.Numbering

variable {d : ℕ} {q : Request d} (e : Numbering q)

def recover :
    e.request.action.colorStabilizer e.request.string →* q.action.colorStabilizer q.string :=
  Subgroup.inclusion e.request_stabilizer.le

theorem onto : Function.Surjective e.recover := by
  rintro ⟨g,hg⟩
  exact ⟨⟨g,e.request_stabilizer.ge hg⟩, rfl⟩

/-- Read the supplied frames, preserving every generator position. -/
def decode (r : Reply e.request) : Reply q :=
  r.project e.recover e.onto

theorem decode_length (r : Reply e.request) :
    (e.decode r).elems.length = r.elems.length := List.length_map e.recover

def items (r : Reply q) : List (PermPair (Nat.card q.P) (Nat.card q.X)) :=
  r.elems.map (e.paired.comp (q.action.colorStabilizer q.string).subtype)

def output (r : Reply q) : Bits := e.payload.output (e.items r)

theorem decode_items (r : Reply e.request) :
    e.request.numberedReply r = e.items (e.decode r) := by
  have h : e.request.paired = e.paired := MonoidHom.ext e.request_paired
  unfold Request.numberedReply
  rw [h]
  have eq : e.items (e.decode r) = _ :=
    List.map_map (g := e.paired.comp (q.action.colorStabilizer q.string).subtype)
      (f := e.recover) (l := r.elems)
  exact eq.symm

theorem decode_bits (r : Reply e.request) :
    replyBits e.request r = e.output (e.decode r) := by
  unfold replyBits
  rw [e.decode_items]
  rfl

theorem paired_injective : Function.Injective e.paired :=
  fun _ _ h => q.injective (e.first.permCongrHom.injective (congrArg Prod.fst h))

theorem items_injective : Function.Injective e.items := by
  rintro ⟨xs,hxs⟩ ⟨ys,hys⟩ h
  have same : xs = ys :=
    List.map_injective_iff.mpr
      (e.paired_injective.comp (q.action.colorStabilizer q.string).subtype_injective) h
  subst ys
  rfl

theorem output_injective : Function.Injective e.output :=
  (Payload.output_injective e.payload).comp e.items_injective

theorem solve_short {f : StringSolver d} (hf : Compressed f) :
    (e.decode (f e.request)).elems.length ≤ Nat.card q.P * Nat.card q.P := by
  rw [e.decode_length]
  exact hf _

end GI.Graph.Numbering
