module

public import Isomorphism.LogSquared.PartitionRAM.Labels
public import Isomorphism.First.Alternative.Promotion.Visible

@[expose] public section

/-! # Compute the exact ordered list used in the terminal frame -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

theorem act_eq {a : ℕ} (j : Faithful.Input a) (s : List j.cover.group) :
    s.map (view j).act = s.map j.cover.group.subtype := by
  rw [table]
  rfl

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {x : ∀ i, Faithful.Input (d i)}

variable (hd : ∀ i, 5 ≤ d i) (hx : ∀ i, 1 < (x i).degree)
    (hw : Word Γ (fun i => (x i).payload.encode))
local notation "term" => (fun i => Faithful.terminal (hd i) (x i) (hx i))
include hw

theorem kernel : PermList Γ (fun i => Promotion.kernel (term i)) := by
  obtain ⟨hm,hp⟩ := labels (x := x) hd hx hw
  obtain ⟨hn,hs,_⟩ := Wide.Wire.cover_data (j := fun i => (x i).toInternal) hw
  have gen : PermList Γ (fun i => (x i).cover.generators.map (view (x i)).act) :=
    Word.congr hs fun i => congrArg (Codec.permutation _).list.put (act_eq (x i) _).symm
  have g := Atom.Pointwise.kernel (fun i => view (x i)) (fun i => (x i).cover.generators)
    (fun i => parts (x i)) hn gen hm hp
  exact Word.congr g fun i => congrArg (Codec.permutation _).list.put
    (act_eq (x i) ((parts (x i)).kernel (x i).cover.generators))

end GI.LogSquared.PartitionRAM
end
