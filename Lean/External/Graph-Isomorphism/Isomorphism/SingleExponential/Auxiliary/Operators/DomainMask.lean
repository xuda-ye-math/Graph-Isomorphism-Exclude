module

public import Isomorphism.SingleExponential.Auxiliary.Site.Labels
public import Isomorphism.SingleExponential.Auxiliary.Site.Prefix
public import GIMachine.Auxiliary.SingleExponential.Operators.Narrow

@[expose] public section

/-!
# Ordered label conversions for an arbitrary normalized frame

Read the union of the selected domains. Mask each generator, then
restrict the result in the filtered letter order. This gives paired
generator lists for conversion in either direction.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

section

variable {q : Instance} {x : Frame Forest.history q} {k : ℕ}
    (d : Forest.Display x (Fin k)) (r : Finset (Fin k))

abbrev ordered (f : Frame Forest.history q) := (action q).comp f.K.subtype

abbrev extended := (ordered x).comp (d.parts.block r).subtype

abbrev restricted :=
  (Ordered.number (Positions.numbers (d.domain r).card)).permCongrHom.toMonoidHom.comp
    (d.action r)

theorem restricted_injective : Function.Injective (restricted d r) :=
  (Ordered.number (Positions.numbers _)).permCongrHom.injective.comp (d.faithful r)

theorem extended_injective : Function.Injective (extended d r) :=
  (faithful q).comp (x.K.subtype_injective.comp (d.parts.block r).subtype_injective)

end

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Instance} {f : ∀ i, Frame Forest.history (q i)}
    {k : α → ℕ} {d : ∀ i, Forest.Display (f i) (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

abbrev Domain (Γ : Formula.Context α) (d : ∀ i, Forest.Display (f i) (Fin (k i)))
    (r : ∀ i, Finset (Fin (k i))) :=
  Cover.Shown Γ (fun i => board (q i)) (fun i => (d i).domain (r i))

theorem union (hs : Num Γ (fun i => (q i).degree)) (a : DomainWire.Listed Γ d)
    (hr : SetWord Γ r) : Domain Γ d r := by
  let n := fun i => (q i).degree
  let m := fun z : Σ i, Fin (n i) => k z.1
  have u := ((hr.liftFin n).liftFin m).mem Sigma.snd (Num.finIndex (Γ.bindFin n) m)
  have v := DomainWire.Listed.entries (d := fun z : Σ i, Fin (n i) => d z.1)
    (Archive.Visible.liftFin a n)
  have b := Cover.Shown.atSlot v (fun z => z.1.2) ((Num.finIndex Γ n).liftFin m)
  apply Cover.Shown.make hs
  apply (bit_exists (Γ := Γ.bindFin n) (n := m) (q := fun z j =>
    j ∈ r z.1 ∧ (board (q z.1)).slot z.2 ∈ (d z.1).D.block j)
    ((DomainWire.Listed.count a).liftFin n) (bit_and u b)).congr
  exact fun z => congrArg bit (propext Finset.mem_biUnion.symm)

namespace Domain

variable (v : Domain Γ d r) (hs : Num Γ (fun i => (q i).degree))
    (hl : PermList Γ (fun i => (f i).localList.map (ordered (f i))))
include v

theorem degree : Num Γ (fun i => Fintype.card (Fin ((d i).domain (r i)).card)) :=
  (Cover.Shown.card v).congr fun _ => (Fintype.card_fin _).symm

theorem masked (g : ∀ i, (f i).K) (hg : Scan.Table Γ (fun i => ordered (f i) (g i))) :
    Scan.Table Γ (fun i => ordered (f i) ((d i).parts.mask (r i) (g i)).val) :=
  DomainWire.mask q _ v (fun i => (q i).π (g i).val) hg
    (fun i => (q i).π ((d i).parts.mask (r i) (g i)).val.val)
    (fun i => (d i).on_mask (r i) (g i)) (fun i => (d i).off_domain (r i) _)

theorem smaller (g : ∀ i, (d i).parts.block (r i))
    (hg : Scan.Table Γ (fun i => ordered (f i) (g i).val)) :
    Scan.Table Γ (fun i => (d i).action (r i) (g i)) :=
  DomainWire.restrict q _ v (fun i => (q i).π (g i).val.val) hg _
    (fun i => (d i).acts (r i) (g i))

include hs hl

theorem entered :
    Scan.Table (Γ.bindFin fun i => (f i).localList.length)
      (fun z => ordered (f z.1) ((d z.1).parts.mask (r z.1) ((f z.1).localList.get z.2)).val) :=
  masked (Γ := Γ.bindFin fun i => (f i).localList.length)
    (q := fun z => q z.1) (f := fun z => f z.1) (k := fun z => k z.1)
    (d := fun z => d z.1) (r := fun z => r z.1)
    (Word.liftFin v fun i => (f i).localList.length) (fun z => (f z.1).localList.get z.2)
    (Atom.Probe.entries (l := fun i => (f i).localList) (f := fun i => ordered (f i)) hl hs)

theorem original :
    PermList Γ (fun i => ((d i).gens (r i)).map (extended (d i) (r i))) := by
  apply Word.congr (Atom.Probe.mapTables (l := fun i => (f i).localList)
    (fun i g => ordered (f i) ((d i).parts.mask (r i) g).val)
    (hl.count.congr fun _ => List.length_map _) (entered v hs hl))
  intro i
  dsimp only
  rw [Forest.Display.gens,List.map_map]
  rfl

theorem chosen :
    PermList Γ (fun i => ((d i).gens (r i)).map (restricted (d i) (r i))) := by
  let m := fun i => (f i).localList.length
  have a := smaller (d := fun z : Σ i, Fin (m i) => d z.1) (r := fun z => r z.1)
    (Word.liftFin v m) (fun z => (d z.1).parts.mask (r z.1) ((f z.1).localList.get z.2))
    (entered v hs hl)
  apply Word.congr (Atom.Probe.mapTables (l := fun i => (f i).localList)
    (fun i g => (d i).action (r i) ((d i).parts.mask (r i) g))
    (hl.count.congr fun _ => List.length_map _) a)
  intro i
  refine Eq.trans ?_ (Scalar.ordered ((d i).gens (r i)) ((d i).action (r i))).symm
  dsimp only
  rw [Forest.Display.gens,List.map_map]
  rfl

theorem convert :
    EqualizerRAM.Convert Γ (fun i => restricted (d i) (r i))
      (fun i => extended (d i) (r i)) :=
  SelectionRAM.recode _ _ (fun i => restricted_injective (d i) (r i))
    (fun i => extended_injective (d i) (r i)) (fun i => (d i).gens (r i))
    (fun i => (d i).gens_top (r i)) (degree v) hs (chosen v hs hl) (original v hs hl)

end Domain
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
