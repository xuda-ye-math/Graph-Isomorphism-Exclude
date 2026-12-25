module

public import Isomorphism.LogSquared.ProjectionRAM.Account
public import Isomorphism.First.Quartic.Ordinary.RowMarked.Expanded
public import GIMachine.First.Direct.Mask.Majority

@[expose] public section

/-! # Recovering both presentations of the input product -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Window
open GI.RAM.Quartic GI.RAM.ShortRead
namespace WindowCall
variable {v : ∀ i, Faithful.Input (d i)}

theorem source_word (h : Word Γ (fun i => (v i).payload.encode)) :
    Num Γ (fun i => (v i).degree) ∧ Word Γ (fun i =>
      Pullback.coset (Wreath.square (v i).cover.group.subtype) (source (v i))) := by
  let x := fun i => (v i).payload
  let u := fun i => (v i).cover.group.subtype
  have hn : Num Γ (fun i => (v i).degree) := h.headField.congr (fun _ => field_zero _ _)
  let y := fun i => (Payload.cosetCodec (x i).degree).put (x i).data.2.2.2
  let pair := fun i => (Payload.cosetCodec (x i).degree).put (x i).data.2.2.1 ++ y i
  let rest := fun i => (Codec.permutation (x i).degree).list.put (x i).data.2.1 ++ pair i
  have body : Word Γ (fun i => (Codec.permutation (x i).degree).list.put (x i).data.1 ++ rest i) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  obtain ⟨_,hr⟩ := FourLists.split_list hn (fun i => (x i).data.1) rest body
  obtain ⟨_,hc⟩ := FourLists.split_list hn (fun i => (x i).data.2.1) pair hr
  have hy := (FourLists.split_coset hn (fun i => (x i).data.2.2.1) y hc).2
  have hx := (Restrict.before_word hc hy).congr fun i => Restrict.before_append _ _
  obtain ⟨ls,la⟩ := Pullback.parts u (fun i => (v i).left) hn hx
  obtain ⟨rs,ra⟩ := Pullback.parts u (fun i => (v i).right) hn hy
  have gens := Diagonal.product u hn (fun i => (v i).left.generators)
    (fun i => (v i).right.generators) ls rs
  exact ⟨hn,Word.append gens (block_table hn hn la ra)⟩

theorem product_table (hn : Num Γ (fun i => (v i).degree))
    (g : ∀ i, GI.Faithful.Window.Pair (v i))
    (h : Scan.Table Γ (fun i => Wreath.square (v i).cover.group.subtype (g i))) :
    Scan.Table Γ (fun i => action (v i) (g i)) := by
  obtain ⟨l,r⟩ := GI.RAM.QuarticProjection.Cyclic.blocks
    (u := fun i => (v i).cover.group.subtype) g hn h
  apply Focus.productTable _ _ hn hn l r
  intro i t
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [Equiv.symm_apply_apply]
  exact action_pair _ _ _ _

end WindowCall

end GI.LogSquared.ProjectionRAM
end
