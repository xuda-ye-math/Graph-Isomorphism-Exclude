module

public import Isomorphism.SingleExponential.Auxiliary.Rectangle.Motion
public import Isomorphism.SingleExponential.Auxiliary.Basis.Output

@[expose] public section

/-!
# Converting a fixed-pair entry to a displayed request

Only the ordered generators of the movement group are used to lift
the actions. All labels and their order are preserved. Two independent
center fields enter the conversion, but the output uses only the
original prime field and the original charged dimension.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Read

variable {α : Type} {Γ : Formula.Context α} {e : α → Entry}
    (h : Read Γ e)
include h

variable (hd : Num Γ (fun i => (e i).degree)) (hs : ∀ i, Forest.Series (e i).G)
include hd

theorem job_lifts : Word Γ (fun i => ((e i).job (hs i)).lifts) := by
  let l := fun i => (e i).listed
  let m := fun i => (l i).length
  have hm := Atom.Probe.count (l := l) (f := fun i => (e i).u) h.labels
  have t := Atom.Probe.entries (l := l) (f := fun i => (e i).u) h.labels hd
  have w := (h.liftFin m).motion_table (hd.liftFin m) (fun z => hs z.1)
    (fun z => (l z.1).get z.2) t
  exact Double.series_word (f := fun i r => ((e i).job (hs i)).lift ((l i).get r)) hm
    (w.congr fun z => (Double.Base.matrix (e z.1).vBasis.2
      (((e z.1).movement (hs z.1)).acting ((l z.1).get z.2))).symm)

theorem job : Double.Read Γ (fun i => (e i).job (hs i)) := by
  have v := h.inside.source
  refine ⟨h.prime,Num.const _ 1,?_,?_,?_,?_,?_,?_,?_,h.labels,h.job_lifts hd hs⟩
  · exact (Word.const _ (Codec.nat.list.list.list.put [[[1]]])).congr
      fun i => (Double.Base.prime_table (p := (e i).p)).symm
  · have w := h.inside.back (fun _ => Subtype.val_injective) (fun i => (e i).x) h.source
    exact w.congr fun i => (singleton_vector (e i).vBasis.2 (e i).x).symm
  · have w := h.inside.back (fun _ => Subtype.val_injective) (fun i => (e i).y) h.target
    exact w.congr fun i => (singleton_vector (e i).vBasis.2 (e i).y).symm
  · exact sub_table (C := fun i => A (e i).fixed) v h.post_image
  · exact sub_data (C := fun i => A (e i).fixed) v h.post_image
  · exact sub_table (C := fun i => B (e i).fixed) v h.pre_image
  · exact sub_data (C := fun i => B (e i).fixed) v h.pre_image

end Read

end GI.RAM.Auxiliary.SingleExponential.Components
