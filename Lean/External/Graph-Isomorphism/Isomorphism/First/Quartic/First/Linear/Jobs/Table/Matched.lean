module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Wreath

@[expose] public section

/-!
# A successful matching generates one short question

The left coset uses the actual first-fit assignment. The right coset
uses the aligned stabilizer columns and the parent transporter. Both
are emitted in the same wreath numbering before the port adapter runs.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Focus

variable {x : Session} (z : Focus x) (h : z.q ≤ x.d) (a : z.grid.Assignment)

abbrev wreath := z.p.request x.R z.a z.c z.u h a

abbrev request : x.Request :=
  ⟨(z.wreath h a).overBase,(z.wreath h a).allowed _ _⟩

abbrev send := z.p.send x.R z.a z.c z.u x.r x.t h a

theorem one : x.visible (z.send h a) = x.script (z.request h a) := by
  change [z.request h a].flatMap x.script = _
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem left :
    Blocks.left (Blocks.inspect (z.filled a).encode) =
      Pullback.coset (Blocks.number x.R z.q) a.coset := by
  have rep : Blocks.Represents x.R a (z.filled a) := ⟨rfl,fun _ _ => rfl⟩
  rw [Blocks.inspect_eq]
  exact rep.left_eq

theorem right :
    Blocks.right (Blocks.inspect (z.filled a).encode) =
      Pullback.coset (Blocks.number x.R z.q) (z.p.right x.R z.a z.u) := by
  rw [Blocks.inspect_eq]
  exact Blocks.right_eq x.R z.p z.a z.u (z.filled a) rfl rfl

end Focus

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem Selected.send (data : Selected Γ x z) (h : ∀ i, (z i).q ≤ (x i).d)
    (a : ∀ i, (z i).grid.Assignment) (word : Word Γ (fun i => ((z i).filled (a i)).encode))
    (live : Ready Γ x (fun i => (z i).send (h i) (a i))) :
    Executes Γ x (fun i => (z i).send (h i) (a i)) := by
  let r := fun i => (z i).wreath (h i) (a i)
  let w := fun i => (z i).request (h i) (a i)
  have view := Blocks.readable word
  have pack := wreathPacket (fun i => (x i).R) r live.degree data.arity live.gens
    ((Blocks.left_word view).congr (fun i => (z i).left (a i)))
    ((Blocks.right_word view).congr (fun i => (z i).right (a i)))
  have call := live.port (Δ := Γ) id id (fun _ _ => rfl) w (fun _ => List.mem_cons_self ..) pack
  have done := Plays.finish call
    (v := fun i => (x i).result ((z i).send (h i) (a i))) (by
      intro β e ans
      exact wreathRecover (fun i => (x (e i)).R) (fun i => r (e i))
        (live.degree.reindex e) (data.arity.reindex e)
        (fun i => (x (e i)).f (w (e i))) ans)
  exact Plays.congr done (fun i => ((z i).one _ _).symm) (fun _ => rfl)

end GI.Quartic.TableRAM

