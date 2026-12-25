module

public import Isomorphism.LogSquared.LocalRAM.TableOperand

@[expose] public section

/-! # Writing the compressed split ticket without enlarging the base -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TablesRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

variable {α : Type} {Γ : Formula.Context α} {x : α → Fiber}
open GI.RAM.ShortRead
variable (a b : ∀ i, (x i).Coset)

namespace Coordinates
variable (h : Coordinates Γ x)
include h

theorem unpacked (ha : Word Γ (fun i => (x i).coset (a i)))
    (hb : Word Γ (fun i => (x i).coset (b i))) :
    Word Γ (fun i => ((x i).raw (a i) (b i)).encode) := by
  apply GI.Quartic.TableRAM.encode (h.shape a b) _ (PermList.empty _) (PermList.empty _) _
    (h.operand a b a ha) (h.operand a b b hb)
  · apply Word.congr h.split.top
    intro i
    let S := (x i).S
    change _ = (Codec.permutation _).list.put
      ((((x i).R.gens.map S.top.rangeRestrict).map S.head.action.rangeRestrict).map
        S.head.action.range.subtype)
    rw [List.map_map,List.map_map]
    rfl
  apply Word.congr h.split.small
  intro i
  let S := (x i).S
  change _ = (Codec.permutation _).list.put
    (((x i).R.gens.map S.localAction.rangeRestrict).map S.localAction.range.subtype)
  rw [List.map_map]
  rfl

theorem write (ha : Word Γ (fun i => (x i).coset (a i)))
    (hb : Word Γ (fun i => (x i).coset (b i))) :
    Word Γ (fun i => ((x i).ticket (a i) (b i)).val.encode) :=
  packed_word (u := fun i => (x i).raw (a i) (b i)) (h.unpacked a b ha hb)

end Coordinates

end GI.LogSquared.Wide.Wire.TablesRun
end
