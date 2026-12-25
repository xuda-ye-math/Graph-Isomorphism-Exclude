module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Cells
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Recover

@[expose] public section

/-!
# Top transport, the ordered lift, and entry kernels
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Source

variable (s : Source)

abbrev recovery := GI.Vector.Affine.Frame.Types.recovery s.N s.gamma
  s.quotient s.readout s.Top.subtype_injective

abbrev Answer := GI.Tables.Answer s.N.G

theorem lifted_label (a : s.Label) (q : s.Top) :
    s.labels.act a (s.quotient.lift q) = s.letter.act a q := by
  have h := s.quotient.labels_apply s.N.action a (s.quotient.lift q)
  rw [s.quotient.right_inv] at h
  exact h.symm

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem topTable (g : ∀ i, (u i).N.G)
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Scan.Table Γ (fun i => (u i).task.top (u i).x.F (g i)) :=
  Affine.TopOnly.Columns.forward (fun i => Jobs.cover (u i).N)
    (fun i => (u i).task.top (u i).x.F) (fun i => (u i).N.gens) (fun i => (u i).view.faithful)
    h.leaf.degree h.degree h.leaf.perms h.top g
    (fun i => (u i).N.generated.symm ▸ Subgroup.mem_top _) hg

theorem topLift (q : ∀ i, (u i).Top)
    (hq : Scan.Table Γ (fun i => (q i).val)) :
    Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).quotient.lift (q i))) :=
  Affine.TopOnly.Columns.pick (fun i => Jobs.cover (u i).N)
    (fun _ => MonoidHom.id _) (fun i => (u i).task.top (u i).x.F) (fun i => (u i).N.gens)
    h.leaf.degree h.degree h.leaf.perms h.top (fun i => (q i).val) hq

theorem topIndex (q : ∀ i, (u i).Top) (hq : Scan.Table Γ (fun i => (q i).val))
    (a : ∀ i, (u i).Label) (ha : Num Γ (fun i => ((u i).number (a i)).val)) :
    Num Γ (fun i => ((u i).number ((u i).letter.act (a i) (q i))).val) := by
  have he := h.moved a (h.label a ha) (fun i => (u i).quotient.lift (q i)) (h.topLift q hq)
  apply h.index
  exact he.congr fun i => congrArg (u i).projection ((u i).lifted_label (a i) (q i))

variable (b : ∀ i, (u i).Answer) (hb : Word Γ (fun i => Jobs.vectorReply (u i).N (b i)))

include hb

theorem projected :
    Word Γ (fun i => Jobs.response (u i).readout ((b i).map
      (GeneratorCoset.project (u i).quotient.π))) :=
  Response.projected (fun i => Jobs.cover (u i).N) (fun i => (u i).readout)
    (fun i => (u i).view.faithful) (fun i => (u i).N.gens) (fun i => (u i).N.generated)
    h.leaf.degree h.degree h.leaf.perms (fun i => (u i).quotient.π) h.top b hb

theorem composed :
    Word Γ (fun i => Jobs.response ((u i).readout.comp (u i).quotient.π) (b i)) :=
  Response.as_composed (fun i => (u i).readout) b (fun i => (u i).quotient.π) (h.projected b hb)

theorem picked (q : ∀ i, (u i).Top) (hq : Scan.Table Γ (fun i => (q i).val)) :
    Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).recovery.pick (b i) (q i))) :=
  Response.pick (fun i => Jobs.cover (u i).N) (fun i => (u i).readout)
    (fun i => (u i).view.faithful) (fun i => (u i).Top.subtype_injective)
    (fun i => (u i).kernel) (fun i => (u i).quotient)
    h.leaf.degree h.degree b hb (h.composed b hb) q hq

theorem entryKernel :
    PermList Γ (fun i => ((u i).recovery.kernel (b i)).map (u i).overKernel) :=
  Response.kernel (fun i => Jobs.cover (u i).N) (fun i => (u i).readout)
    (fun i => (u i).view.faithful) (fun i => (u i).Top.subtype_injective)
    (fun i => (u i).kernel) (fun i => (u i).quotient)
    h.leaf.degree h.degree b hb (h.composed b hb)

theorem selected (q : ∀ i, (u i).Top) (hq : Scan.Table Γ (fun i => (q i).val)) :
    Scan.Table Γ (fun i => Jobs.cover (u i).N ((u i).recovery.select (b i) (q i))) := by
  let g := fun i => (u i).recovery.pick (b i) (q i)
  let t := fun i => (u i).quotient.π (g i)
  have hp := h.picked b hb q hq
  have ht := h.topLift t (h.topTable g hp)
  have nd := h.leaf.degree
  apply Word.congr ((hp.mul (ht.inv nd) nd).mul (h.topLift q hq) nd)
  intro i
  simp only [Projection.Recovery.select,map_mul,map_inv,t,g]

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
