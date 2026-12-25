module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.LogSquared.DescentRAM.Visit
public import GIMachine.Quartic.Affine.Change.Quotient
public import GIMachine.Quartic.Affine.Change.Residual
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Select
public import GIMachine.Quartic.Affine.Twisted.Complete

@[expose] public section

/-!
# The physical packets for both children

The represented affine action is restricted to the actual generators
of the upper answer. The saved lower continuation consists of the
degree and the projected representative, in this order.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3300
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
open GI.LogSquared.Wide

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {a : α → Root}

open Tape Labels GI.RAM.Quartic

namespace Node

abbrev tag {a : Root} (b : Node a) := Affine.decision b.M (b.M.select b.positive)

theorem selection {b : ∀ i, Node (a i)} (word : Word Γ (fun i => (b i).input)) :
    Word Γ (fun i => (b i).tag) := by
  have data := Affine.Data.read (M := fun i => (b i).M)
    (u := fun i => (b i).act) (x := fun i => (b i).x) word
  exact data.select Nonunit.twisted (fun i => (b i).positive)

end Node

namespace Fork

variable {t : ∀ i, Fork (a i)}

theorem opened (word : Word Γ (fun i => (t i).b.input))
    (rows : Word Γ (fun i => (t i).rows)) :
    Word Γ (fun i => call (t i).upper.input ++ call (t i).keep) := by
  have data := Affine.Data.read (M := fun i => (t i).b.M)
    (u := fun i => (t i).b.act) (x := fun i => (t i).b.x) word
  have hx := Affine.Change.quotient data (fun i => (t i).C) rows
  exact (write false hx).append (write false (writePair word rows))

variable {h : ∀ i, (t i).Hit}

theorem continued (word : Word Γ (fun i => (t i).top)) :
    Word Γ (fun i => call (h i).lower.input ++ back (h i).carry) := by
  have both : Word Γ (fun i => Labels.pair (t i).keep (t i).upper.output) :=
    (flag (tag := fun _ => false) (u := fun i => Labels.pair (t i).keep (t i).upper.output) word).2
  obtain ⟨saved,answer⟩ := readPair both
  obtain ⟨input,rows⟩ := readPair saved
  have data := Affine.Data.read (M := fun i => (t i).b.M)
    (u := fun i => (t i).b.act) (x := fun i => (t i).b.x) input
  have coset : Word Γ (fun i => (Payload.cosetCodec (a i).q.n).put
      ((h i).z.project (t i).b.act)) := by
    apply (answer.drop (Num.const Γ 1)).congr
    intro i
    unfold Node.output
    rw [(h i).hit]
    rfl
  have hx := Affine.Change.residual_of Affine.evaluates data (fun i => (t i).C) rows
    (fun i => (t i).b.view.faithful) (fun i => (h i).z) (fun i => (h i).correct) coset
  have hr := (Affine.Change.parts data (fun i => (h i).z) coset).2
  exact (write false hx).append (write true (data.degree.put.append hr))

theorem shifted (word : Word Γ (fun i => (h i).bottom)) :
    Word Γ (fun i => back (Solvable.reply (t i).b.act (h i).shifted)) := by
  have both : Word Γ (fun i => Labels.pair (h i).carry (h i).lower.output) :=
    (flag (tag := fun _ => true) (u := fun i => Labels.pair (h i).carry (h i).lower.output) word).2
  obtain ⟨carry,answer⟩ := readPair both
  obtain ⟨m,rep⟩ := readNat carry
  exact write true (Solvable.shift (fun i => (t i).b.act)
    (fun i => (listGroup (h i).z.generators).subtype)
    (fun i => (h i).z.rep) (fun i => (h i).lower.result.data) m rep answer)

end Fork

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
end
