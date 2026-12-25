module

public import GIReduce.LogSquared.Coordinates.LineRelation

@[expose] public section

/-! # A line digit selects exactly the related target index -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

namespace Physical
variable {E V W Z : Type} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [AddCommGroup Z] [Module E Z]

variable [DecidableEq E] {a : Option (LineTable E V)} {b : Option (LineTable E W)}
  {e : V ≃ₗ[E] W}

theorem selectDigits (h : Follows e a b)
    (na : Nonempty (choice a).I) (nb : Nonempty (choice b).I)
    (m : Fin (lineDigit a na).count) (n : Fin (lineDigit b nb).count)
    {A : LineTable E V} {B : LineTable E W} (ha : a = some A) (hb : b = some B) :
    select h ((lineDigit a na).key m) = (lineDigit b nb).key n ↔ related A B e m.val n.val := by
  subst a b
  change A.Compatible B e at h
  change A.Index at m
  change B.Index at n
  change LineTable.move h m = n ↔ _
  constructor
  · intro he
    exact ⟨m,_,rfl,congrArg Fin.val he,LineTable.move_sends h m⟩
  rintro ⟨i,j,hi,hj,hs⟩
  rw [← Fin.ext hi,← Fin.ext hj]
  exact (LineTable.move_sends h i).unique hs

end Physical

end GI.LogSquared.Coordinates.Native
end
