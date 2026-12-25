module

public import Isomorphism.Controller.Trials
public import GIMachine.Graph.Controller.Anchors

@[expose] public section

/-!
# Interface of a single rooted comparison

Only a minimum-peak source anchor and a target with matching component
order and peak reach this block. The output is a sparse table in the
original labels. Zero denotes a position outside the source component.
-/

namespace GI.Graph.Rooted

open GI.RAM GI.RAM.GraphControl GI.Graph.Search

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n}

abbrev At (G : SimpleGraph (Fin n)) (a : Fin n) := G.connectedComponentMk a

abbrev Map (G H : SimpleGraph (Fin n)) (a b : Fin n) :=
  {u : (At G a).toSimpleGraph ≃g (At H b).toSimpleGraph // (u ⟨a,rfl⟩).val = b}

/-- Each field is a unary natural, and the whole vector starts with its order. -/
noncomputable def sparse (u : Map G H a b) (i : Fin n) : ℕ := by
  classical
  exact if hi : G.connectedComponentMk i = At G a then (u.val ⟨i,hi⟩).val.val+1 else 0

noncomputable def wire : Option (Map G H a b) → Bits
  | none => [false]
  | some u => true :: (Codec.nat.vector n).put (sparse u)

def entry (deg : ℕ) (r t : Rows n) (saved : Bits) (a b : Fin n) : State :=
  (((anchored deg r t).set 30 saved).set 9 (ones (a.val+1))).set 3 (ones (b.val+1))

/-- The ordered pair body also handles singleton components. The caller
keeps an unrelated word in register 30. Its length and contents do not
contribute to the local work of this comparison. -/
def Solves (ctx : Interface) (body : Block) (A k : ℕ) : Prop :=
  ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n),
    Presents r G → Presents t H → 0 < actualDegree r t →
    ∀ (a b : Fin n), leader r a = true →
      componentSize r a = componentSize t b → score r a = score t b →
    ∀ (saved : Bits) (f : StringSolver (internalDegree r t)), Compressed f →
      ∃ (result : Option (Map G H a b)), ∃ work qs,
        Block.Eval (ctx.port f) body (entry ctx.degree r t saved a b)
          ((entry ctx.degree r t saved a b).set 0 (wire result)) work qs ∧
        (result = none ↔ ¬ Nonempty (Map G H a b)) ∧
        qs.length ≤ 3 * componentSize r a ∧
        (∀ q ∈ qs, Fits (score r a + score r a) q) ∧ work ≤ A*(n+2)^k

end GI.Graph.Rooted
