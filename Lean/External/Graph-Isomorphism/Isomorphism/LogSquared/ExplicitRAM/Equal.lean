module

public import Isomorphism.LogSquared.ExplicitRAM.Close
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Comparing finite bit strings with no alphabet assumption
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Quartic.Large.Linear.Jobs.Transport

variable {α β : Type} {Γ : Context α} {v n : α → ℕ} {c : ∀ i, Cover (Fin (v i))}


open GI.RAM.First.Quartic.LabelScheme

private theorem equal_iff (x y : Bits) :
    x = y ↔ x.length = y.length ∧
      ∀ j : Fin x.length, (x.drop j.val).headD false = (y.drop j.val).headD false := by
  refine ⟨by rintro rfl; exact ⟨rfl,fun _ => rfl⟩,?_⟩
  rintro ⟨len,h⟩
  apply List.ext_getElem len
  intro i hi hj
  simpa [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj] using h ⟨i,hi⟩

theorem equal {x y : α → Bits} (hx : Word Γ x) (hy : Word Γ y) :
    Num Γ (fun i => bit (x i = y i)) := by
  let n := fun i => (x i).length
  have a := headBit ((hx.liftFin n).drop (Num.finIndex Γ n))
  have b := headBit ((hy.liftFin n).drop (Num.finIndex Γ n))
  have u := bit_eq_num a b
  have v := bit_forall (q := fun i j => ((x i).drop j.val).headD false =
      ((y i).drop j.val).headD false) hx.length (by
    apply u.congr
    intro z
    apply congrArg bit
    apply propext
    cases ((x z.1).drop z.2.val).headD false <;>
      cases ((y z.1).drop z.2.val).headD false <;> simp [bit])
  exact (bit_and (bit_eq_num hx.length hy.length) v).congr
    (fun i => congrArg bit (propext (equal_iff _ _).symm))

end GI.LogSquared.Explicit.Wire
end
