module

public import GIMachine.First.Atom.Pointwise.Domain
public import Isomorphism.First.Alternative.Labels.Key
public import Isomorphism.LogSquared.WideRAM.Gate

@[expose] public section

/-! # The canonical terminal quotient in the original point numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

section
variable {a : ℕ} (j : Faithful.Input a)
def view : Atom.View where
  G := j.cover.group
  X := Fin j.degree
  D := j.domain
  n := j.degree
  e := Equiv.refl _
  order := by change (List.finRange _).map id = _; rw [List.map_id]

theorem table : (view j).act = j.cover.group.subtype := by
  apply MonoidHom.ext
  intro g
  change (Equiv.refl _).permCongr (j.domain.ρ.toPerm g) = g.val
  change (Equiv.refl _).permCongr ((RightAction.ofPerm j.cover.group.subtype).toPerm g) = _
  rw [RightAction.toPerm_ofPerm]
  rfl

def parts := j.domain.terminal j.cover.generators j.cover.generated

theorem ordered :
    j.domain.points.map (fun z => (parts j).points.idxOf (Quotient.mk _ z)) =
      List.ofFn (fun z => ((parts j).cell z).val) := by
  rw [List.ofFn_eq_map]
  rfl

theorem length : Fintype.card (Quotient (parts j).r) = (parts j).points.length :=
  (Fintype.card_congr (parts j).number).trans (Fintype.card_fin _)

end

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {x : ∀ i, Faithful.Input (d i)}

theorem labels (hd : ∀ i, 5 ≤ d i) (hx : ∀ i, 1 < (x i).degree)
    (hw : Word Γ (fun i => (x i).payload.encode)) :
    Num Γ (fun i => Fintype.card (Quotient (parts (x i)).r)) ∧
    Word Γ (fun i => fields ((x i).domain.points.map fun z =>
      (parts (x i)).points.idxOf (Quotient.mk _ z))) := by
  have key := Promotion.labels (x := x) hd hx hw
  simp only [Promotion.key,owners,fields_cons] at key
  obtain ⟨hm,rest⟩ := First.Labels.readNat key
  exact ⟨hm.congr fun i => (length (x i)).symm,
    (First.Labels.readNat rest).2.congr fun i => congrArg fields (ordered (x i)).symm⟩

end GI.LogSquared.PartitionRAM
end
