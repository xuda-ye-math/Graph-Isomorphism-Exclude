module

public import GIMachine.Quartic.RowDiagonal.Intake
public import GIMachine.Quartic.Aligned.Joined.Control
public import GIMachine.First.Direct.Extension.Stabilizer
public import GIMachine.First.Atom.Lift.Result
public import GIReduce.Bound.Ordinary.Linked.Translate

@[expose] public section

/-!
# Ordered transport on linked rows

Transfer the row action from the quotient generating list to the cover
generators. The paired Schreier search then exposes the chosen transporter
and the entire stabilizer list, in the order of the original input.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image GI.Faithful GI.Faithful.Linked

namespace Data

variable {α : Type} {Γ : Context α} {d m s k n : α → ℕ}
    {G Q : α → Type} [∀ a, Group (G a)] [∀ a, Group (Q a)]
    {t : ∀ a, Input (d a) (m a) (s a) (k a) (n a) (G a) (Q a)}

variable (h : Data Γ t)
include h

theorem labelGenerators :
    PermList Γ (fun a => (t a).generators.map (t a).S.labels.toPerm) := by
  let l := fun a => (t a).generators.map (t a).S.top
  have hl : PermList Γ (fun a => (l a).map (t a).numbered.action) := by
    apply Word.congr h.top
    intro a
    simp only [l,List.map_map]
    rfl
  have hw := Atom.Lift.transfer (fun a => (t a).numbered.action)
    (fun a => (t a).S.rows.toPerm) (fun a => (t a).numbered.injective)
    (fun a => (t a).numbered.gens) l (fun a => (t a).numbered.generated)
    h.topDegree h.rowCount h.numbered h.rows hl
  apply Word.congr hw
  intro a
  dsimp only [l]
  rw [List.map_map]
  apply congrArg (Codec.permutation _).list.put
  apply List.map_congr_left
  intro g _
  ext i
  simp [GI.Faithful.Linked.System.labels,RightAction.comap,RightAction.toPerm_apply]

theorem rowPairs :
    Scan.Batch Γ (fun a => (t a).generators.map ((t a).cover.prod (t a).S.labels.toPerm)) :=
  Direct.Extension.paired (fun a => (t a).generators) (fun a => (t a).cover)
    (fun a => (t a).S.labels.toPerm) h.degree h.rowCount h.cover h.labelGenerators

theorem transporter (i j : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val))
    (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => QuarticJoined.reply (t a).coverNumbered ((t a).transporter (i a) (j a))) := by
  let P := fun a => (t a).generators.map ((t a).cover.prod (t a).S.labels.toPerm)
  have header : Word Γ (fun a => Request.header (P a)) :=
    h.degree.put.append (h.rowCount.put.append h.rowPairs)
  have req : Word Γ (fun a => Align.request (P a) (i a) (j a)) :=
    header.append ((hi.add (Num.const _ 1)).put.append (hj.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := P) (i := i) (j := j) req).congr
  intro a
  unfold Align.reply
  exact congrArg (Payload.cosetCodec _).option.put
    (Align.projected (t a).coverNumbered (t a).S.labels (i a) (j a) (t a).cover)

theorem subgroupGens (i : ∀ a, Fin (k a)) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => ((t a).subgroupGens (i a)).map (fun g => (t a).cover g.val)) := by
  have hg := Direct.Extension.ordered (fun a => (t a).coverNumbered)
    (fun a => (t a).S.labels) i (fun a => (t a).cover) h.degree h.rowCount hi h.rowPairs
  apply Word.congr hg
  intro a
  apply congrArg (Codec.permutation _).list.put
  let H := (t a).S.isotropy (i a)
  change (Tables.Layer.stabilizerList (t a).coverNumbered (t a).S.labels (i a)).map
    ((t a).cover ∘ H.subtype) = ((t a).subgroupGens (i a)).map ((t a).cover ∘ H.subtype)
  rw [← List.map_map,← List.map_map,Tables.Layer.stabilizerList,Tables.inside_map,
    Input.subgroupGens,Service.fullList,Service.liftList_map]
  rfl

end Data
end GI.RAM.Quartic.Focus
