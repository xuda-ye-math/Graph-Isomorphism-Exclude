module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Cells
public import Isomorphism.First.Caller.Align.Exact

@[expose] public section

/-!
# Choosing one ordered pair of parents

Each active packet is transitive. Its quotient action is transitive as
well, so the parent transporter returned by the fixed search is present.
The alignment routine recovers both projections of that exact transporter
and the two ordered lists of images of its Schreier generators.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Graph.FirstPlans.Frame.Layers (alignInput alignOutput alignedRaw)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)

structure Focus (x : Session) where
  board : x.Board
  large : 2 ≤ board.n
  a : Fin (board.arity large)
  b : Fin (board.arity large)

namespace Focus

variable {x : Session} (z : Focus x)

abbrev p := z.board.parent z.large
abbrev σ := z.board.upper z.large
abbrev c := z.board.cell
abbrev q := (z.p.children z.a).points.length
abbrev search := transporter x.R z.σ z.a z.b
abbrev pair := bundle x.R z.p z.a z.b z.c

theorem present : z.search.isSome := by
  obtain ⟨g,hg⟩ := z.board.orbit z.large z.a z.b
  have he : g ∈ (GeneratorCoset.interpret z.search).solutions := by
    rw [search,transporter_exact]
    exact hg
  cases e : z.search with
  | none =>
    rw [e] at he
    exact False.elim he
  | some _ => rfl

abbrev transport := z.search.get z.present
abbrev u := z.transport.rep
abbrev grid := z.p.grid z.a z.c z.u
abbrev raw := First.Blocks.raw x.R z.p z.a z.c z.u

theorem found : transporter x.R z.σ z.a z.b = some z.transport :=
  (Option.some_get z.present).symm

theorem matchRows : z.σ.act z.a z.u = z.b :=
  Layer.moves _ _ _ z.found

theorem paired : z.pair.output = true :: z.raw.encode := by
  rw [pair,output_wire,alignOutput,z.found]
  rfl

abbrev job {k : ℕ} (hd : 5 ≤ x.d) (U : PrimitiveService x.r x.d k) :=
  z.board.task hd U z.large z.a z.b

end Focus

variable {α β : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

structure Selected (Γ : Context α) (x : α → Session) (z : ∀ i, Focus (x i)) : Prop
    extends Header Γ x where
  board : Word Γ (fun i => (z i).board.word)
  left : Num Γ (fun i => (z i).a.val)
  right : Num Γ (fun i => (z i).b.val)

namespace Selected

variable (h : Selected Γ x z)

include h

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Selected Δ (fun i => x (e i)) (fun i => z (e i)) :=
  ⟨h.toHeader.weaken inc,h.board.weaken inc,h.left.weaken inc,h.right.weaken inc⟩

theorem reindex (e : β → α) :
    Selected (Γ.reindex e) (fun i => x (e i)) (fun i => z (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem pair : Word Γ (fun i => (z i).pair.wire) := by
  let h₂ := fun i => (z i).large
  have cl := Session.Board.labels h₂ h.board
  have up := Session.Board.induced h₂ h.board
  exact (h.left.put.append (h.right.put.append (up.append (cl.append h.board)))).congr
    (fun i => (wire_eq (x i).R (z i).p (z i).a (z i).b (z i).c).symm)

theorem raw : Word Γ (fun i => (z i).raw.encode) := by
  have out := First.Align.Bundle.output_word (z := fun i => (z i).pair) h.pair
  apply (out.drop (Num.const Γ 1)).congr
  intro i
  rw [(z i).paired]
  rfl

theorem arity : Num Γ (fun i => (z i).q) :=
  (h.raw.field (Num.const _ 1)).congr (fun i => by
    rw [First.Blocks.Raw.encode,field_succ,field_zero])

end Selected
end GI.Quartic.TableRAM

