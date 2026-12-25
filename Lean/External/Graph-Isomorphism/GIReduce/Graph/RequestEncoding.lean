module

public import GIModel.Vector
public import GITheory.Group.Cover
public import GIReduce.Graph.Size

@[expose] public section

/-!
# Explicit data sent to a string solver

Each generator is stored as two permutations, one faithful and one on
string positions. The two columns are kept together. The numbered input
determines the entire answer subgroup, even if the original vertex and
flag types or their enumerations differ.
-/

namespace GI.Graph

abbrev PermPair (p x : ℕ) := Equiv.Perm (Fin p) × Equiv.Perm (Fin x)
abbrev Body (p x : ℕ) := List (PermPair p x) × (Fin x → ℕ)

/-- The finite permutation domains are determined by the two prefix lengths. -/
structure Payload where
  p : ℕ
  x : ℕ
  body : Body p x

namespace Payload

def pairCodec (p x : ℕ) := (Codec.permutation p).pair (Codec.permutation x)

def bodyCodec (p x : ℕ) : Codec (Body p x) :=
  (pairCodec p x).list.pair (Codec.nat.vector x)

def encode (w : Payload) : Bits :=
  Codec.nat.put w.p ++ (Codec.nat.put w.x ++ (bodyCodec w.p w.x).put w.body)

def decode (b : Bits) : Option Payload := do
  let (p, t) ← Codec.nat.read b
  let (x, u) ← Codec.nat.read t
  let body ← (bodyCodec p x).decode u
  return ⟨p, x, body⟩

@[simp] theorem decode_encode (w : Payload) : decode (encode w) = some w := by
  simp [decode, encode]

theorem encode_injective : Function.Injective encode :=
  fun _ _ h => Option.some.inj (by simpa only [decode_encode] using congrArg decode h)

def acting (p x : ℕ) : RightAction (PermPair p x) (Fin x) :=
  RightAction.ofPerm (MonoidHom.snd _ _)

/-- The subgroup recoverable from the data alone. -/
def answer (w : Payload) : Subgroup (PermPair w.p w.x) :=
  listGroup w.body.1 ⊓ (acting w.p w.x).colorStabilizer w.body.2

end Payload

noncomputable section

variable {d : ℕ}

namespace Request

/-- Number the two domains and retain the correlation between the actions. -/
def paired (q : Request d) : q.A →* PermPair (Nat.card q.P) (Nat.card q.X) :=
  (((Finite.equivFin q.P).permCongrHom.toMonoidHom).comp q.faithful).prod
    (((Finite.equivFin q.X).permCongrHom.toMonoidHom).comp q.action.toPerm)

theorem paired_injective (q : Request d) : Function.Injective q.paired := by
  intro g h e
  apply q.injective
  apply (Finite.equivFin q.P).permCongrHom.injective
  exact congrArg Prod.fst e

def colors (q : Request d) (i : Fin (Nat.card q.X)) :=
  q.string ((Finite.equivFin q.X).symm i)

abbrev payload (q : Request d) : Payload :=
  ⟨Nat.card q.P, Nat.card q.X, q.generators.elems.map q.paired, q.colors⟩

theorem generated (q : Request d) : listGroup q.payload.body.1 = q.paired.range := by
  change listGroup (q.generators.elems.map q.paired) = _
  rw [listGroup_map, show listGroup q.generators.elems = ⊤ from q.generators.spans, Subgroup.map_top]

theorem payload_class (q : Request d) : GammaHat d (listGroup q.payload.body.1) := by
  rw [q.generated]
  exact GammaHat.of_surjective q.paired.rangeRestrict q.paired.rangeRestrict_surjective q.classBound

theorem colors_paired (q : Request d) (g : q.A) (i : Fin (Nat.card q.X)) :
    q.colors ((q.paired g).2 i) =
      q.string (q.action.toPerm g ((Finite.equivFin q.X).symm i)) := by
  let e := Finite.equivFin q.X
  change q.string (e.symm (e (q.action.toPerm g (e.symm i)))) = _
  rw [Equiv.symm_apply_apply]

theorem paired_comap (q : Request d) :
    ((Payload.acting q.payload.p q.payload.x).colorStabilizer q.payload.body.2).comap q.paired =
      q.action.colorStabilizer q.string := by
  apply Subgroup.ext
  intro g
  have original := mem_point_string q.action.toPerm q.string g
  rw [RightAction.ofPerm_toPerm] at original
  change q.paired g ∈ (RightAction.ofPerm (MonoidHom.snd _ _)).colorStabilizer q.colors ↔ _
  rw [mem_point_string, original]
  change (∀ i, q.colors ((q.paired g).2 i) = q.colors i) ↔ _
  simp only [colors_paired]
  exact ((Finite.equivFin q.X).symm.surjective.forall (p := fun x => q.string (q.action.toPerm g x) = q.string x)).symm

/-- Projecting the full original answer equals solving the numbered data. -/
theorem map_answer (q : Request d) :
    (q.action.colorStabilizer q.string).map q.paired = q.payload.answer := by
  rw [← q.paired_comap, Subgroup.map_comap_eq, Payload.answer, q.generated]

/-- Store an actual returned generator list in the same numbering. -/
def numberedReply (q : Request d) (r : Reply q) : List (PermPair q.payload.p q.payload.x) :=
  r.elems.map (q.paired.comp (q.action.colorStabilizer q.string).subtype)

theorem numberedReply_exact (q : Request d) (r : Reply q) :
    listGroup (q.numberedReply r) = q.payload.answer := by
  rw [numberedReply, listGroup_map, show listGroup r.elems = ⊤ from r.spans,
    ← Subgroup.map_map, Subgroup.map_top, Subgroup.subtype_range, q.map_answer]

/-- Retain the two domain sizes so answers on different carriers can be compared. -/
def answerCode (q : Request d) (r : Reply q) :
    Σ p x : ℕ, Subgroup (PermPair p x) :=
  ⟨q.payload.p, q.payload.x, listGroup (q.numberedReply r)⟩

/-- Equal bit strings force the same numbered subgroup for any two valid replies,
regardless of their generator order or repetition. -/
theorem answerCode_eq {e : ℕ} (q : Request d) (t : Request e)
    (h : q.payload.encode = t.payload.encode) (r : Reply q) (s : Reply t) :
    q.answerCode r = t.answerCode s := by
  rw [answerCode, answerCode, numberedReply_exact, numberedReply_exact]
  exact congrArg (fun w : Payload => (⟨w.p, w.x, w.answer⟩ :
    Σ p x : ℕ, Subgroup (PermPair p x))) (Payload.encode_injective h)

/-- The projection is also injective, so a numbered solution has a unique
original preimage. -/
def answerEquiv (q : Request d) : q.action.colorStabilizer q.string ≃* q.payload.answer :=
  let K := q.action.colorStabilizer q.string
  let f := q.paired.comp K.subtype
  let lift := f.codRestrict q.payload.answer fun g => q.map_answer ▸
    Subgroup.mem_map_of_mem q.paired g.property
  MulEquiv.ofBijective lift (by
    constructor
    · intro g h e
      exact Subtype.ext (q.paired_injective (congrArg Subtype.val e))
    · rintro ⟨y, hy⟩
      rw [← q.map_answer] at hy
      obtain ⟨g, hg, he⟩ := hy
      exact ⟨⟨g, hg⟩, Subtype.ext he⟩)

end Request

/-- A service on the numbered finite data suffices for the abstract query API. -/
abbrev PayloadSolver (d : ℕ) :=
  ∀ w : Payload, GammaHat d (listGroup w.body.1) → Generators w.answer

def ofPayloadSolver (service : PayloadSolver d) : StringSolver d := fun q =>
  (service q.payload q.payload_class).project q.answerEquiv.symm.toMonoidHom
    q.answerEquiv.symm.surjective

end

end GI.Graph
