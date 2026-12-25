module

public import GIMachine.Link
public import GIReduce.Graph.RequestBounds
public import GIModel.MainStatements

@[expose] public section

/-!
# Interface between the graph controller and the stabilizer program

A request crosses the interface as a bit string. A second register
retains the degree computed by the caller. The abstract group and its
class certificate exist only in the proof. A block may use private
scratch space satisfying its entry predicate and must restore the frame.
-/

namespace GI.Graph

open RAM

structure Interface where
  slot : Nat
  degree : Nat
  different : degree ≠ slot
  ready : State → Prop

variable {d n : Nat}

/-- This word is computed from the input rows. It is independent of the
external degree upper bound in the public theorem. -/
def Interface.prepared (ctx : Interface) (d : Nat) (s : State) : Prop :=
  ctx.ready s ∧ s.reg ctx.degree = Codec.nat.put d

/-- The service can read the internal degree and the encoded actions. -/
def Interface.port (ctx : Interface) (f : StringSolver d) (q : Request d)
    (s t : State) : Prop :=
  ctx.prepared d s ∧ s.reg ctx.slot = q.payload.encode ∧
    t = s.set ctx.slot (replyBits q (f q))

/-- The same finite program is required at every degree. It receives
no witness of group-class membership. -/
structure StringImplementation (ctx : Interface) where
  program : Program
  C : Nat
  a : Nat
  b : Nat
  solve : ∀ d, StringSolver d
  short : ∀ d, 5 ≤ d → Compressed (solve d)
  execute : ∀ d, 5 ≤ d → Block.Implements program (ctx.port (solve d))
    (fun q => Budget C a b q.payload.encode.length d)

/-- A concrete traversal may choose different orderings of the vertices
and different isomorphisms between indistinguishable components. -/
def witnessCode (G H : SimpleGraph (Fin n)) (answer : Option (Equiv.Perm (Fin n)))
    (out : Bits) : Prop :=
  ∃ (g : G ≃g G) (h : H ≃g H),
    out = (Codec.answer n).put (answer.map fun σ => (g.toEquiv.trans σ).trans h.toEquiv)

theorem witnessCode.exact {G H : SimpleGraph (Fin n)} {answer out}
    (e : witnessCode G H answer out) (ok : Correct G H answer) :
    ∃ other, Correct G H other ∧ out = (Codec.answer n).put other := by
  obtain ⟨g, h, rfl⟩ := e
  cases answer with
  | none => exact ⟨none, ok, rfl⟩
  | some σ =>
    refine ⟨_, ?_, rfl⟩
    exact fun i j => g.map_adj_iff.symm.trans ((ok _ _).trans h.map_adj_iff.symm)

theorem witnessCode.literal (G H : SimpleGraph (Fin n)) (answer : Option (Equiv.Perm (Fin n))) :
    witnessCode G H answer ((Codec.answer n).put answer) := by
  refine ⟨SimpleGraph.Iso.refl, SimpleGraph.Iso.refl, ?_⟩
  cases answer <;> rfl

/-- A concrete implementation may skip comparisons. Its actual requests
must fit the domain and list bounds of the mathematical traversal. -/
structure Dominated (actual plan : List (Request d)) : Prop where
  count : actual.length ≤ plan.length
  fits : ∀ w, (∀ q ∈ plan, Fits w q) → ∀ q ∈ actual, Fits w q

theorem Dominated.refl (qs : List (Request d)) : Dominated qs qs :=
  ⟨le_rfl, fun _ h => h⟩

theorem Dominated.bounds {G H : SimpleGraph (Fin n)} {hG : DegreeBound G d} {hH : DegreeBound H d}
    {f : StringSolver (max 5 d)} {qs : List (Request (max 5 d))}
    (h : Dominated qs ((graphPlan G H hG hH).requests f)) (hf : Compressed f) :
    qs.length ≤ 12 * n ^ 2 ∧ ∀ q ∈ qs, q.payload.encode.length ≤ 409600 * (n+2)^12 :=
  ⟨h.count.trans (graphPlan_quadratic _ _ _ _ _),
   fun q hq => (h.fits _ (graphPlan_fits hf G H hG hH) q hq).requestBits.trans (width_bits n)⟩

/-- The controller must realize the graph traversal using only finite local
code and calls. The local estimate includes loading and writing the answer.
It excludes every instruction performed inside a service invocation. -/
structure Controller (ctx : Interface) where
  code : Block
  A : Nat
  k : Nat
  simulate : ∀ {n : Nat} (G H : SimpleGraph (Fin n)) (r s : Rows n),
    0 < n → Presents r G → Presents s H →
    ∀ (hG : DegreeBound G (actualDegree r s)) (hH : DegreeBound H (actualDegree r s))
      (f : StringSolver (internalDegree r s)), Compressed f →
    ∃ final work qs,
      Block.Eval (ctx.port f) code (State.initial (encodeInput r s)) final work qs ∧
      witnessCode G H (compareGraphs f G H hG hH) (final.reg 1) ∧
      Dominated qs ((graphPlan G H hG hH).requests f) ∧
      (encodeInput r s).length + work + (final.reg 1).length ≤ A * (n+2)^k

end GI.Graph
