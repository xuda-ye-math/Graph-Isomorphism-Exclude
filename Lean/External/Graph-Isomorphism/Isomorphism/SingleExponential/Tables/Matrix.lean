module

public import Isomorphism.SingleExponential.Tables.Hierarchy

@[expose] public section

/-!
# One execution for every ordered pair of parent rows

The matrix fill uses the original list of pairs. Every cell inherits
the restriction of the live port to just its own requests. The action
header is independent of the returned matrix.
-/

noncomputable section

namespace GI.Quartic.TableRAM.SingleExponential

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

section

open GI.Graph.FirstPlans.Frame.Layers (header packet columns)

namespace Progress

variable {x : Instance} (t : Progress x) (h : 2 ≤ t.board.n)

abbrev job := x.task t.board t.fixed h

theorem job_inside (i j : Fin (t.board.arity h)) (w : x.session.Request) (hw : x.session.used (t.job h i j) w) :
    x.session.used (t.part h) w := by
  rw [Session.used,part,Instance.stage,Fixed.matrix,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]
  exact List.mem_flatMap.mpr ⟨(i,j), Layer.pairs_mem _ _, hw⟩

theorem scripts :
    ((List.finRange (t.board.arity h)).product (List.finRange (t.board.arity h))).flatMap
      (fun ij => x.session.visible (t.job h ij.1 ij.2)) = x.session.visible (t.part h) := by
  rw [Session.visible,part,Instance.stage,Fixed.matrix,Query.requests_bind,Query.requests,List.append_nil,
    Collect.requests,List.flatMap_assoc]
  rfl

theorem encoded :
    header x.R (t.board.upper h) ++ Batch.packed
      (fun i => Batch.packed fun j => x.session.result (t.job h i j)) =
    (packet x.R (t.board.upper h) ((t.part h).run x.f)).encode := by
  let z := (t.part h).run x.f
  have eq (i j : Fin (t.board.arity h)) : (t.job h i j).run x.f = z i j :=
    (Fixed.matrix_apply _ x.f i j).symm
  simp only [Session.result,eq]
  let f := fun i j => (z i j).map (GeneratorCoset.project x.R.action)
  let c := (Payload.cosetCodec x.s).option
  change header x.R (t.board.upper h) ++ Batch.packed
    (fun i => Batch.packed fun j => c.put (f i j)) = (packet x.R (t.board.upper h) z).encode
  have eqRow (i : Fin (t.board.arity h)) : Batch.packed (fun j => c.put (f i j)) =
      (c.vector (t.board.arity h)).put (f i) := Batch.packed_codec c (f i)
  simp only [eqRow]
  rw [Batch.packed_codec (c.vector (t.board.arity h)) f]
  simp only [packet, Tables.Packet.encode, header, First.Request.header, List.append_assoc]
  rw [← List.append_assoc (Codec.nat.put (Graph.FirstPlans.Frame.Layers.columns x.R (t.board.upper h)).length)]
  rfl

end Progress

structure Target (x : Instance) where
  t : Progress x
  large : 2 ≤ t.board.n
  a : Fin (t.board.arity large)
  b : Fin (t.board.arity large)

namespace Target

variable {x : Instance} (z : Target x)

abbrev job := z.t.job z.large z.a z.b
abbrev focus : Focus x.session := ⟨z.t.board,z.large,z.a,z.b⟩

end Target

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}
variable {z : ∀ i, Target (x i)}

structure Given (Γ : Context α) (x : α → Instance) (z : ∀ i, Target (x i)) : Prop
    extends Data Γ x where
  board : Word Γ (fun i => (z i).t.board.word)
  left : Num Γ (fun i => (z i).a.val)
  right : Num Γ (fun i => (z i).b.val)

theorem Given.weaken (h : Given Γ x z) {e : β → α} (inc : Inclusion Γ Δ e) :
    Given Δ (fun i => x (e i)) (fun i => z (e i)) :=
  ⟨h.toData.weaken inc,h.board.weaken inc,h.left.weaken inc,h.right.weaken inc⟩

theorem Given.reindex (h : Given Γ x z) (e : β → α) :
    Given (Γ.reindex e) (fun i => x (e i)) (fun i => z (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

def Pairs : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Instance) (z : ∀ i, Target (x i)),
    Given Γ x z → Ready Γ (fun i => (x i).session) (fun i => (z i).job) →
    Executes Γ (fun i => (x i).session) (fun i => (z i).job)

theorem Pairs.stages (run : Pairs) : Stages := by
  intro α Γ x data t input h p live
  let q := fun i => (t i).job (h i)
  let l := fun i j z => (x i).session.visible (q i j z)
  let u := fun i j z => (x i).session.result (q i j z)
  have cell : Batch.Pairs Γ l u := by
    intro β Δ f addr he j z hj hz
    let inc : Inclusion Γ Δ f := ⟨addr,he⟩
    have port := (live.weaken inc).restrict (fun i => (x (f i)).session.used (q (f i) (j i) (z i)))
      (fun i => (t (f i)).job_inside (h (f i)) (j i) (z i))
    exact run (fun i => x (f i)) (fun i => ⟨t (f i),h (f i),j i,z i⟩)
      ⟨data.weaken inc,input.weaken inc,hj,hz⟩ port
  have m := Session.Board.count h input
  have col := Session.Board.induced h input
  have raw := Plays.square m cell
  apply Plays.congr (u := fun i => header (x i).R ((t i).board.upper (h i)) ++
    Batch.packed (fun j => Batch.packed (u i j)))
    (Plays.finish raw (fun f grid => (col.reindex f).append grid))
  · exact fun i => (t i).scripts (h i)
  · exact fun i => (t i).encoded (h i)

end

/-!
## Aligning the parent pair at the original cutoff

Both parts of the scan threshold come from the true image parameter.
The degree of the covering presentation never enters an exponent.
-/

section

open GI.RAM.First GI.RAM.First.Blocks.Greedy
open GI.Graph.FirstPlans.Frame.Layers.Align (wire_eq)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}
variable {z : ∀ i, Target (x i)}

namespace Data

variable (h : Data Γ x)
include h

theorem price : Num Γ (fun i => (Scales.mk (x i).d).P) := h.scale

theorem measure : Num Γ (fun i => (x i).t.measure (x i).R) :=
  (Num.const Γ 16).add h.input.length

theorem cutoff : Num Γ (fun i => Row.Enumeration.cap (x i).d ((x i).t.measure (x i).R)) :=
  (Cap.fixed_power h.price 11).mul (Cap.fixed_power h.measure 11)

end Data

namespace Given

variable (h : Given Γ x z)
include h

theorem size : Num Γ (fun i => (x i).s) :=
  (read (x := fun i => (x i).session) h.input).1.degree

theorem aligned : Word Γ (fun i => (z i).focus.pair.wire) := by
  let h₂ := fun i => (z i).large
  have cl := Session.Board.labels h₂ h.board
  have up := Session.Board.induced h₂ h.board
  exact (h.left.put.append (h.right.put.append (up.append (cl.append h.board)))).congr
    (fun i => (wire_eq (x i).R (z i).focus.p (z i).a (z i).b (z i).focus.c).symm)

theorem raw : Word Γ (fun i => (z i).focus.raw.encode) := by
  have out := First.Align.Bundle.output_word (z := fun i => (z i).focus.pair) h.aligned
  apply (out.drop (Num.const Γ 1)).congr
  intro i
  rw [(z i).focus.paired]
  rfl

theorem arity : Num Γ (fun i => (z i).focus.q) :=
  (h.raw.field (Num.const _ 1)).congr (fun i => by
    rw [First.Blocks.Raw.encode,field_succ,field_zero])

theorem stabilizers : Scan.Batch Γ (fun i => (z i).focus.raw.stabilizers) := by
  let v := fun i => (z i).focus.instanceData
  have b : Word Γ (fun i => (v i).wire) := h.raw
  exact (Restrict.before_word (columns_word b) (matrix_word b)).congr
    (fun i => Restrict.before_append _ _)

end Given

end

/-!
## The ordered capped scan and dispatch on long blocks

The scan keeps the stabilizer lift alongside its child permutation.
This is essential when different lifts induce the same permutation:
the first lift in the specified enumeration is used.
-/

section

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

end

end GI.Quartic.TableRAM.SingleExponential
