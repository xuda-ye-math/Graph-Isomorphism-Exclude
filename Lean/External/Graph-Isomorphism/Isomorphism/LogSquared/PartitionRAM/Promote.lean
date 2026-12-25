module

public import Isomorphism.LogSquared.PartitionRAM.Blocks

@[expose] public section

/-! # Write the enlarged ambient generators and the inherited cosets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers.Visible
open GI.Service
variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {x : ∀ i, Faithful.Input (d i)}

variable (hd : ∀ i, 5 ≤ d i) (hx : ∀ i, 1 < (x i).degree)
    (hw : Word Γ (fun i => (x i).payload.encode))
local notation "term" => (fun i => Faithful.terminal (hd i) (x i) (hx i))
include hw

theorem coset_pair : Word Γ (fun i => Promotion.cosets (x i)) := by
  obtain ⟨hs,h⟩ := First.Labels.readNat (n := fun i => (x i).degree)
    (x := fun i => (Payload.bodyCodec _).put (x i).payload.data) hw
  obtain ⟨_,h⟩ := First.FourLists.split_list hs (fun i => (x i).payload.data.1)
    (fun i => (((Codec.permutation (x i).degree).list).pair
      ((Payload.cosetCodec _).pair (Payload.cosetCodec _))).put (x i).payload.data.2) h
  exact (First.FourLists.split_list hs (fun i => (x i).payload.data.2.1)
    (fun i => Promotion.cosets (x i)) h).2

theorem promoted : Word Γ (fun i => (term i).promote.payload.encode) := by
  obtain ⟨hn,hg,_⟩ := Wide.Wire.cover_data (j := fun i => (x i).toInternal) hw
  have g := ((blocks (x := x) hd hx hw).append hg).compressed hn
  exact (hn.put.append (Word.append g
    ((Word.bit Γ false).append (coset_pair (x := x) hw)))).congr fun i =>
      (Promotion.payload (term i)).symm

theorem roots : PermList Γ (fun i => FrameTable.roots (term i).frame) := by
  have hn : Num Γ (fun i => (x i).degree) := (First.Labels.readNat hw).1
  exact Word.congr ((blocks (x := x) hd hx hw).compressed hn) fun i =>
    congrArg (Codec.permutation _).list.put (Promotion.kernel_eq (term i))

theorem registers : Word Γ (fun i => installedVector (term i).frame) := by
  obtain ⟨hn,_,hr⟩ := Wide.Wire.cover_data (j := fun i => (term i).promote.toInternal)
    (promoted (x := x) hd hx hw)
  exact installed (d := d) (j := fun i => (term i).promote.toInternal)
    (F := fun i => (term i).frame) hn (Promotion.labels (x := x) hd hx hw)
    (fun i => terminal_pointwise (term i)) (roots (x := x) hd hx hw) hr

end GI.LogSquared.PartitionRAM
end
