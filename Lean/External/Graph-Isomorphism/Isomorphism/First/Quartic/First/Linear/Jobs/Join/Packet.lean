module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Cell
public import GIMachine.First.Restrict.Assemble
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# The whole projected table packet

The row and column loops use the same transmitted label order. Each
successful projected cell is compressed in the joint group. The resulting
word is the actual packet expected by the table procedure, including
the degree, the row count and both images of every retained generator.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}
    (h : Data Γ X) (valid : ∀ a, (X a).a.gate)

include h valid

theorem cellAt (r s : ∀ a, Fin (X a).count)
    (hr : Num Γ (fun a => (r a).val)) (hs : Num Γ (fun a => (s a).val)) :
    Word Γ (fun a => (Payload.cosetCodec (X a).dimension).option.put
      ((projected (X a).a (valid a)).body.2 (r a) (s a))) := by
  let i := fun a => (X a).orderIndex.symm (r a)
  let k := fun a => (X a).orderIndex.symm (s a)
  have hi : Num Γ (fun a => label (X a).a (i a)) :=
    hr.congr fun a => congrArg Fin.val ((X a).orderIndex.apply_symm_apply (r a)).symm
  have hk : Num Γ (fun a => label (X a).a (k a)) :=
    hs.congr fun a => congrArg Fin.val ((X a).orderIndex.apply_symm_apply (s a)).symm
  apply (h.reduced i k hi hk).congr
  intro a
  have p := projected_cell (X a).a (valid a) (i a) (k a)
  have e : ordinal (X a).a (i a) = r a := (X a).orderIndex.apply_symm_apply _
  have f : ordinal (X a).a (k a) = s a := (X a).orderIndex.apply_symm_apply _
  rw [e,f] at p
  exact congrArg (Payload.cosetCodec (X a).dimension).option.put p.symm

theorem grid :
    Word Γ (fun a => (Tables.Packet.matrixCodec (X a).dimension (X a).count).put
      (projected (X a).a (valid a)).body.2) := by
  let n := fun a => (X a).count
  let m := fun z : Σ a, Fin (n a) => n z.1
  let w := fun a => (Payload.cosetCodec (X a).dimension).option
  let cells := fun a => (projected (X a).a (valid a)).body.2
  apply Restrict.vector_word (c := fun a => (w a).vector (n a)) (f := cells) h.count
  apply Restrict.vector_word (c := fun z => w z.1)
    (f := fun z => cells z.1 z.2) (h.count.liftFin n)
  exact ((h.liftFin n).liftFin m).cellAt (fun z => valid z.1.1)
    (fun z => z.1.2) Sigma.snd ((Num.finIndex Γ n).liftFin m) (Num.finIndex (Γ.bindFin n) m)

theorem packet :
    Word Γ (fun a => (projected (X a).a (valid a)).encode) :=
  h.jointDegree.put.append (h.count.put.append (Word.append (h.columns valid) (h.grid valid)))

theorem measure :
    Num Γ (fun a => ((X a).a.projectedTable (valid a)).measure (X a).a.projectedTop) :=
  (Num.const Γ 16).add (h.packet valid).length

end Data

abbrev Valid := {q : Query // q.a.gate}
abbrev input (q : Valid) := q.val.word
abbrev tableInput (q : Valid) := (projected q.val.a q.property).encode

theorem project : Labels.Transform input tableInput :=
  fun X hw => (Data.of_word (X := fun a => (X a).val) hw).packet (fun a => (X a).property)

theorem project_program :
    ∃ (p : ℕ → Program) (C r : ℕ), ∀ (m : ℕ) (q : Valid) (s : State), First.high m s →
      RunsTo (p m) (s.set 0 (input q)) (s.set 0 (tableInput q)) (C * ((input q).length+1)^r) :=
  project.program

end GI.Quartic.Large.Linear.Jobs.Join
