module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Action
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Movement
public import GIMachine.First.Align.OnList
public import GIMachine.First.Align.Transport
public import GIMachine.First.Direct.Extension.Columns
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# Reading transporters in a second numbered action

Pair the two permutations of every generator, run the ordered
Schreier scan and project the resulting list and representative
to the original letters.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM.Action

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation GI.Auxiliary.SingleExponential.Components.Covering.Movement

variable {α : Type} {Γ : Context α} {s n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {π : ∀ i, G i →* Perm (s i)} {ρ : ∀ i, RightAction (G i) (Fin (n i))}
    (a : Action Γ π ρ) (hs : Num Γ s) (l : ∀ i, List (G i))
    (hl : ∀ i, listGroup (l i) = ⊤) (labels : PermList Γ (fun i => (l i).map (π i)))
    (tr : ∀ i j k, ∃ g, (ρ i).act j g = k)
    (j k : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val))
    (hk : Num Γ (fun i => (k i).val))
include a hs labels

theorem list : PermList Γ (fun i => (l i).map (ρ i).toPerm) := by
  let m := fun i => (l i).length
  have e := Atom.Probe.entries (l := l) (f := fun i => π i) labels hs
  exact Atom.Probe.mapTables (l := l) (fun i => (ρ i).toPerm)
    (Atom.Probe.count (l := l) (f := fun i => π i) labels)
    (a.table (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
      (fun z => (l z.1).get z.2) e)

include hj hk

private theorem aligned :
    Word Γ (fun i => Solvable.reply (π i) (some
      ⟨Sift.stabilizerList (ρ i) (j i) (l i),
        representative (ρ i) (tr i) (l i) (hl i) (j i) (k i)⟩)) := by
  have n := a.count
  have act := a.list hs l labels
  let ps := fun i => (l i).map ((π i).prod (ρ i).toPerm)
  have hp : Scan.Batch Γ ps := Direct.Extension.paired (fun i => l i)
    (fun i => π i) (fun i => (ρ i).toPerm) hs n labels act
  have header : Word Γ (fun i => Request.header (ps i)) :=
    hs.put.append (n.put.append hp)
  have req : Word Γ (fun i => Align.request (ps i) (j i) (k i)) :=
    header.append ((hj.add (Num.const _ 1)).put.append (hk.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := ps) (i := j) (j := k) req).congr
  intro i
  have he : Align.onList (l i) (ρ i) (j i) (k i) = some
      ⟨Sift.stabilizerList (ρ i) (j i) (l i),
        representative (ρ i) (tr i) (l i) (hl i) (j i) (k i)⟩ := by
    change (seek (ρ i) (l i) (j i) (k i)).map _ = _
    rw [seek_eq (ρ i) (tr i) _ (hl i)]
    rfl
  unfold Align.reply
  have w := Align.onList_project (l i) (ρ i) (j i) (k i) (π i)
  rw [he] at w
  exact congrArg (Payload.cosetCodec _).option.put w

theorem movement :
    Scan.Table Γ (fun i => π i (representative (ρ i) (tr i) (l i) (hl i) (j i) (k i))) ∧
      PermList Γ (fun i => (gens (ρ i) (l i) (hl i) (j i)).map
        fun t => π i t.val) := by
  have z := Solvable.parts (fun i => π i)
    (fun i => some ⟨Sift.stabilizerList (ρ i) (j i) (l i),
      representative (ρ i) (tr i) (l i) (hl i) (j i) (k i)⟩) hs (a.aligned hs l hl labels tr j k hj hk)
  refine ⟨z.2,?_⟩
  apply Word.congr z.1
  intro i
  change (Codec.permutation _).list.put
    ((Sift.stabilizerList (ρ i) (j i) (l i)).map (π i)) = _
  rw [← gens_map (ρ i) _ (hl i),List.map_map]
  rfl

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM.Action
