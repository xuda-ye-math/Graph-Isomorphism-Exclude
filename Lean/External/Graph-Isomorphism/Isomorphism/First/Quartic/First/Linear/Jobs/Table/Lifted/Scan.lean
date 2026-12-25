module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Selection

@[expose] public section

/-!
# The ordered capped scan and dispatch on long blocks

The scan keeps the stabilizer lift alongside its child permutation.
This is essential when different lifts induce the same permutation:
the first lift in the specified enumeration is used.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Blocks.Greedy

namespace Target

variable {x : Instance} (z : Target x)

abbrev scan := Row.Enumeration.scan x.R x.t z.focus.p z.a x.d

theorem scanned :
    let n := Row.Enumeration.cap x.d (x.t.measure x.R)
    Scan.state z.focus.raw.stabilizers n n = z.scan.map z.focus.columns := by
  let g := x.R.action.comp (z.focus.σ.stabilizer z.a).subtype
  exact Scan.state_eq (z.focus.p.children z.a).action g
    (Layer.stabilizerList x.R z.focus.σ z.a) _

abbrev price := Row.Enumeration.units x.R x.t z.focus.p z.a x.d *
  (x.t.measure x.R) ^ (rates x.d).operation

abbrev dispatch := Row.Enumeration.dispatch x.service x.R x.t x.hd x.hk x.hg z.focus.p
  z.t.board.bounded z.t.fixed z.focus.c z.a (z.t.board.primitive z.large z.a) z.focus.u

theorem dispatch_eq : z.job = .charge z.price z.dispatch := by
  change Row.Enumeration.pair x.service x.R x.t x.hd x.hk x.hg z.focus.p
    z.t.board.bounded z.t.fixed z.focus.c z.a (z.t.board.primitive z.large z.a) z.b = _
  rw [Row.Enumeration.pair,z.focus.found]

theorem listed_eq (h : x.d < z.focus.q) (l : z.focus.Lifts) (e : z.scan = some l) :
    z.job = .charge z.price (z.focus.listed x.pos l) := by
  rw [z.dispatch_eq,dispatch,Row.Enumeration.dispatch,dite_eq_right (Nat.not_le_of_lt h)]
  split
  · rename_i m hm
    have eq : m = l := Option.some.inj (hm.symm.trans e)
    subst l
    rfl
  · rename_i hn
    exact (Option.some_ne_none _ (e.symm.trans hn)).elim

end Target

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}
variable {z : ∀ i, Target (x i)}

namespace Given

variable (h : Given Γ x z)
include h

theorem scan : Scan.Optional Γ (fun i => (z i).scan.map (z i).focus.columns) := by
  have out := Scan.optional_result h.size h.arity h.cutoff h.stabilizers
  exact Word.congr out (fun i => congrArg
    (Tables.Packet.columnCodec (x i).s (z i).focus.q).list.option.put (z i).scanned)

theorem overflow : Num Γ (fun i => Image.bit ((z i).scan = none)) :=
  emptyBit (z := fun i => (z i).scan) (fun i l =>
    (Tables.Packet.columnCodec (x i).s (z i).focus.q).list.option.put (l.map (z i).focus.columns))
    h.scan (fun _ => rfl) (fun _ _ => rfl)

theorem lifts (l : ∀ i, (z i).focus.Lifts) (e : ∀ i, (z i).scan = some (l i)) :
    Scan.Batch Γ (fun i => (z i).focus.columns (l i)) := by
  apply Word.congr (Scan.Optional.batch h.scan)
  intro i
  dsimp only
  rw [e i]
  rfl

end Given

end GI.Quartic.TableRAM.Lifted
