module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Visible

@[expose] public section

/-!
# All rows and matrices of a selected-subgroup request

The order proof uses the initial point list inherited through every
recursive step. The target includes the representative of the relaxed
coset. The image formulas apply to the selected subgroup itself.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

variable {α β : Type} {Γ : Formula.Context α} {t : α → Patch}

namespace Data

variable (h : Data Γ t)
include h

variable (r : ∀ i, (t i).S) (hr : Scan.Table Γ (fun i => (t i).u (r i)))

theorem selected_tables :
    PermList Γ (fun i => ((t i).question (r i)).generators.map
      ((t i).request (h.visible.ordered i) (r i)).act) := by
  have hw := h.project.list (fun i => (t i).C.generators) h.selected
  apply Word.congr hw
  intro i
  dsimp only
  rw [(t i).question_act]
  exact congrArg (Codec.permutation _).list.put
    (SelectionRAM.internal_numbered (t i).points (t i).C.generators).symm

theorem matrices :
    Word (Γ.bindFin fun i => (internal (t i).C.generators).length)
      (fun z => Elimination.rows (units (t z.1).b).tests
        ((units (t z.1).b).gens.map ((t z.1).x.N.D.action.act
          ((t z.1).element ((internal (t z.1).C.generators).get z.2))).conj.toLinearMap)) := by
  let s := fun i => internal (t i).C.generators
  have ht := Atom.Probe.entries (l := s) (f := fun i => (t i).w) h.selected_inner h.degree
  exact conjugateMatrix (h.visible.seen.liftFin (fun i => (s i).length))
    (fun z => (t z.1).element ((s z.1).get z.2)) ht

include hr

theorem request : LinearRAM.Given Γ (fun i => (t i).request (h.visible.ordered i) (r i)) := by
  have hV := h.visible.seen
  refine ⟨hV.prime,h.width,h.degree,hV.n.mul hV.n,h.selected_tables r,h.selected_inner,
    source hV,?_,h.matrices⟩
  apply (target hV (fun i => (t i).tail (r i)) h.degree (h.tail r hr)).congr
  intro i
  exact congrArg (Elimination.rows (units (t i).b).tests) ((t i).equation (r i)).symm

theorem answer (run : LinearRAM.Serves) :
    Word Γ (fun i => Pullback.reply (t i).w ((t i).reply (r i))) :=
  (h.request r hr).serve run

end Data
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.RestoreRAM

