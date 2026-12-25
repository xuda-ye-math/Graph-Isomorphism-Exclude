module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Orbit

@[expose] public section

/-!
# One execution for every ordered pair of parent rows

The matrix fill uses the original list of pairs. Every cell inherits
the restriction of the live port to just its own requests. The action
header is independent of the returned matrix.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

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


end GI.Quartic.TableRAM.Lifted
