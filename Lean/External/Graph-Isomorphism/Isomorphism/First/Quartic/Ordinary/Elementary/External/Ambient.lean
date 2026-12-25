module

public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Entries
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Packet
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Split

@[expose] public section

/-!
# From the checked matrix to the actual ambient table reply
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open Affine.Induced

open GI.Faithful.Ordinary.Elementary

namespace Board

variable (z : Board) (hf : z.s.valid z.plan)

include hf in
theorem check : z.C.passes z.cells z.b.hg = true :=
  z.C.pass_of_good z.pair.source z.pair.target z.cells z.b.hg (z.grid_good hf)

abbrev table := z.C.checked z.cells z.b.hg (z.check hf)

abbrev limits : Table.Limits z.s.F z.s.c z.s.r (z.b.M.available z.b.hg) (z.table hf) :=
  Available.limits z.b.hg z.b.hz (z.C.small z.cells z.b.hg z.b.hz (z.check hf)) z.b.ht z.b.H

abbrev ambient := Table.run z.s.T (z.limits hf)

theorem requests_eq : z.rest.requests z.s.f = (z.ambient hf).requests z.s.f := by
  dsimp only [rest,TopPrincipal.finish]
  rw [dite_eq_left (z.check hf),Query.requests_bind,Query.requests,List.append_nil]
  rfl

theorem table_valid : z.s.valid (z.ambient hf) := by
  intro q hq
  apply (z.accepted hf).2 q
  rw [z.requests_eq hf]
  exact hq

theorem reply_eq :
    Jobs.response (z.b.M.available z.b.hg).action ((z.ambient hf).run z.s.f) =
      Jobs.response z.b.u (z.plan.run z.s.f) := by
  have compact := (Table.correct z.s.T (z.limits hf) z.s.f z.correct z.priced
    (z.table_valid hf)).2
  rw [z.plan_answer]
  dsimp only [rest,TopPrincipal.finish]
  rw [dite_eq_left (z.check hf),Query.run_bind,Query.run]
  rw [GI.Vector.Affine.Frame.clip_eq _ (by
    rw [Nat.card_eq_fintype_card,← sq]
    exact compact)]
  exact Affine.Seed.reply_eq z.b.view z.b.hg _

theorem matrix :
    z.packed = (Tables.Packet.matrixCodec z.b.m z.rows).put
      (TablePacket.display z.b.u z.b.M.gens (z.table hf)).body.2 := by
  let c := (Payload.cosetCodec z.b.m).option
  let f := fun i j => (z.C.entries z.cells i j).map (GeneratorCoset.project z.b.u)
  change Batch.packed (fun i => Batch.packed (fun j => c.put (f i j))) =
    (c.vector z.rows |>.vector z.rows).put f
  have e (i : z.Row) : Batch.packed (fun j => c.put (f i j)) =
      (c.vector z.rows).put (f i) := Batch.packed_codec c (f i)
  simp only [e]
  exact Batch.packed_codec (c.vector z.rows) f

end Board

private theorem display_eq {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m}
    (v : Affine.Descent.View M u) (hg : GammaHat d M.G) (t : Tables.Input M.G) :
    TablePacket.display u M.gens t = t.packet (M.available hg) := by
  have e := v.size
  subst m
  rw [← v.numbered_eq]
  rfl

namespace Recorded

variable {α : Type} {Γ : Formula.Context α}
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    {z : α → Board} (h : Recorded Γ T z)

include h

theorem packet (w : Word Γ (fun i => (z i).packed)) :
    Word Γ (fun i =>
      (((z i).table (h.clean i)).packet ((z i).b.M.available (z i).b.hg)).encode) := by
  let t := fun i => (z i).table (h.clean i)
  let u := fun i => (z i).b.u
  let l := fun i => (z i).b.M.gens
  have hc := TablePacket.columns u l t h.data.degree h.length h.data.perms h.permuted
  have hm := w.congr (fun i => (z i).matrix (h.clean i))
  have d : Word Γ (fun i => (TablePacket.display (u i) (l i) (t i)).encode) :=
    h.data.degree.put.append (h.length.put.append (Word.append hc hm))
  exact d.congr fun i => congrArg Tables.Packet.encode
    (display_eq (z i).b.view (z i).b.hg (t i))

theorem playTable (good : TableRAM.EnumerationComputes T Timing.work) (w : Word Γ (fun i => (z i).packed)) :
    Plays Γ (fun i => (z i).s.trace (z i).rest)
      (fun i => Jobs.response (z i).b.u ((z i).plan.run (z i).s.f)) := by
  apply (h.ready.table good (fun i => (z i).limits (h.clean i))
    (h.packet w) (fun i => (z i).table_valid (h.clean i))).congr
  · exact fun i => congrArg (List.map (z i).s.message) ((z i).requests_eq (h.clean i)).symm
  exact fun i => (z i).reply_eq (h.clean i)

theorem play (good : TableRAM.EnumerationComputes T Timing.work) (g : HandlesPairs Γ z) :
    Plays Γ (fun i => (z i).s.trace (z i).plan)
      (fun i => Jobs.response (z i).b.u ((z i).plan.run (z i).s.f)) := by
  simp only [Board.plan_trace]
  apply (h.grid g).bind
  exact fun e w => (h.reindex e).playTable good w

end Recorded

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
