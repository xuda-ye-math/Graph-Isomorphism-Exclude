module

public import Isomorphism.LogSquared.FrameRAM.ImageClip

@[expose] public section

/-! # Write the image generators without reordering the paired stabilizer list -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : α → Sheet}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed
variable {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}

variable {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}

variable {p : ∀ i, (b i).node.Model}

abbrev rowElement {v : Sheet} (y : v.Mark) (a : v.stop y) := v.node.v.q.incl a.val.val

abbrev projectedPerm {v : Sheet} (r : v.node.Model) (y : v.Mark) (a : v.stop y) :
    Perm v.node.degree := ((numbering r y).act.comp (send y)) a

theorem send_apply {v : Sheet} (r : v.node.Model) (y : v.Mark) (a : v.stop y) :
    (Codec.permutation v.node.degree).put (r.cropped v.B (rowElement y a)) =
    (Codec.permutation v.node.degree).put (projectedPerm r y a) := by
  rw [rowElement,projectedPerm,Model.cropped,Model.clip_eq,MonoidHom.comp_apply]
  rfl

theorem Ordered.project (h : Ordered Γ D w x t) (c : Model.Cuts Γ p l)
    (m : Mask Γ (fun i => (b i).node) l (fun i => (b i).B)) :
    Projected Γ D w x t (fun i => numbering (p i) (x i)) := by
  refine ⟨h,h.data.degree,?_⟩
  let s := fun i => stabilizerGens (D i) (w i) (x i)
  let f := fun i => atRow (x i)
  have n := Atom.Probe.count (l := s) (f := fun i => ⇑(f i)) h.stabilizer
  have he := Atom.Probe.entries (l := s) (f := fun i => ⇑(f i)) h.stabilizer h.data.degree
  let k := fun i => (s i).length
  have inc : Inclusion Γ (Γ.bindFin k) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hm : Mask (Γ.bindFin k) (fun z => (b z.1).node) (fun z => l z.1)
      (fun z => (b z.1).B) := by
    intro β Δ e j
    exact m (e := Sigma.fst ∘ e) ⟨j.port ∘ some,fun r i => j.value (some r) i⟩
  have ha : Scan.Table (Γ.bindFin k) (fun z => (p z.1).perm (rowElement (x z.1) ((s z.1).get z.2))) := by
    apply Word.congr he
    intro z
    simp only [rowElement,Model.agrees, f, atRow, repr, MonoidHom.comp_apply, Subgroup.subtype_apply]
  have hg := c inc (fun z => (b z.1).B) hm (fun z => rowElement (x z.1) ((s z.1).get z.2)) ha
  apply Atom.Probe.mapTables (n := fun i => (b i).node.degree) (l := s)
    (fun i => projectedPerm (p i) (x i)) n
  apply Word.congr hg
  intro z
  have hsend := send_apply (v := b z.1) (p z.1) (x z.1) ((s z.1).get z.2)
  dsimp only
  with_reducible exact hsend

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
