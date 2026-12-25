module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Rows
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs
public import Isomorphism.First.Alternative.Short.Compress.Reply

@[expose] public section

/-!
# Returning a short answer to the table solver

Merge the base domains at a fixed destination block, using the shared
outer permutation once. Apply the same change of numbering in order
to every generator and then the representative. The final shortening
is the one performed by the mathematical table adapter.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Faithful.Ordinary.Table

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (d i) (s i) (G i)) (w : ∀ i, Question (d i) (G i))

theorem merge (shape : Shape Γ (fun i => request (R i) (w i)))
    (z : ∀ i, (request (R i) (w i)).Source)
    (hz : Scan.Table Γ (fun i => (request (R i) (w i)).onSource (z i))) :
    Scan.Table Γ (fun i => ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action
      (backward (R i) (w i) (z i))) := by
  obtain ⟨top,aux⟩ := components shape z hz
  apply row_table (fun i => addAuxiliary (R i) (w i).extra)
    (fun i => backward (R i) (w i) (z i)) (shape.top.add shape.small) shape.blocks
  refine ⟨top.outer,?_⟩
  let n := fun i => (w i).problem.q
  let p := fun v : (i : α) × Fin (n i) => ((z v.1).base v.2).1.val
  let u := fun v : (i : α) × Fin (n i) => ((z v.1).base v.2).2.val
  have b := block_table (p := p) (q := u) (shape.top.liftFin n) (shape.small.liftFin n)
    top.base aux.base
  apply Word.congr b
  intro v
  exact congrArg (fun y : Perm (s v.1) => (Codec.permutation _).put
    (Lift.block (s v.1) (w v.1).extra.degree (y,u v)))
    ((R v.1).inverse_spec ((z v.1).base v.2).1).symm

theorem projectList {A B : α → Type} {m n : α → ℕ}
    (l : ∀ i, List (A i)) (u : ∀ i, A i → Perm (m i)) (v : ∀ i, B i → Perm (n i))
    (f : ∀ i, A i → B i) (hm : Num Γ m)
    (hl : PermList Γ (fun i => (l i).map (u i)))
    (move : ∀ (z : ∀ i : (j : α) × Fin (l j).length, A i.1),
      Scan.Table (Γ.bindFin (fun i => (l i).length)) (fun i => u i.1 (z i)) →
      Scan.Table (Γ.bindFin (fun i => (l i).length)) (fun i => v i.1 (f i.1 (z i)))) :
    PermList Γ (fun i => ((l i).map (f i)).map (v i)) := by
  have len : Num Γ (fun i => (l i).length) := hl.count.congr fun i => List.length_map _
  have read := mapped (l := l) (f := u) hm hl
  have tr := move (fun i => (l i.1).get i.2) read
  simp only [List.map_map]
  exact Atom.Probe.mapTables (l := l) (fun i z => v i (f i z)) len tr

theorem mergeList (shape : Shape Γ (fun i => request (R i) (w i)))
    (l : ∀ i, List (request (R i) (w i)).Source)
    (hl : PermList Γ (fun i => (l i).map (request (R i) (w i)).onSource)) :
    PermList Γ (fun i => ((l i).map (backward (R i) (w i))).map
      ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action) := by
  apply projectList l (fun i => (request (R i) (w i)).onSource)
    (fun i => ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action)
    (fun i => backward (R i) (w i)) shape.degree hl
  intro z h
  let k := fun i => (l i).length
  exact merge (α := (i : α) × Fin (k i)) (Γ := Γ.bindFin k)
    (d := fun v => d v.1) (s := fun v => s v.1) (G := fun v => G v.1)
    (fun v => R v.1) (fun v => w v.1) (shape.liftFin k) z h

theorem returnWord (shape : Shape Γ (fun i => request (R i) (w i)))
    (z : ∀ i, (request (R i) (w i)).Reply)
    (valid : ∀ i, (request (R i) (w i)).Good (z i))
    (hz : Word Γ (fun i => (request (R i) (w i)).wireReply (z i))) :
    Word Γ (fun i => (w i).problem.response (addAuxiliary (R i) (w i).extra)
      (recover (R i) (w i) (z i))) := by
  let r := fun i => request (R i) (w i)
  let H := fun i => (w i).problem.group (addAuxiliary (R i) (w i).extra)
  let φ := fun i => backward (R i) (w i)
  let a := fun i => (z i).getD ⟨[],1⟩
  have hn := shape.blocks.add (shape.blocks.mul (shape.top.add shape.small))
  let source := fun i => (r i).onSource
  obtain ⟨gs,rep⟩ := Pullback.parts source a shape.degree
    (Pullback.content source z shape.degree hz)
  have coset : Word Γ (fun i => Pullback.coset (H i).action ((a i).project (φ i))) :=
    Word.append (mergeList R w shape (fun i => (a i).generators) gs)
      (merge R w shape (fun i => (a i).rep) rep)
  have raw : Word Γ (fun i => Pullback.reply (H i).action
      ((truncate (R i) (w i) (z i)).map (GeneratorCoset.project (φ i)))) := by
    apply (hz.iteTop ((Word.bit Γ true).append coset) (Word.bit Γ false)).congr
    intro i
    rw [truncate_exact _ _ _ (valid i)]
    dsimp only [a]
    cases z i <;> rfl
  exact QuarticProjection.Cyclic.shorten (fun i => (H i).action)
    (fun i => (H i).injective) (fun i => Fibers.member (H i)) (fun i => Fibers.member_spec (H i))
    (fun i => (truncate (R i) (w i) (z i)).map (GeneratorCoset.project (φ i))) hn raw

end GI.Quartic.TableRAM
