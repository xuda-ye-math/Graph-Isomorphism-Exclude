module

public import GIReduce.Bound.LogSquared.Focused.Rate

@[expose] public section

/-!
# Installing the early branch at the two required scales

All exponents are uniform over the addresses, covers, shifts and
replies. It remains to implement the split table service and to
justify the chosen fee for the local instructions.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Focused
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}


open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
namespace Early
open Track

open Track.Child
variable {e p b m : ℕ}

def relax {G Q : Type} [Group G] [Group Q] {l s r n p' b' : ℕ}
    {Y : Linked.Presented d l s r n G Q} {A D : Y.Side} {t : Perm n}
    (L : Comparison A D t F c w u b p) (hw : b ≤ b') (hc : p ≤ p') :
    Comparison A D t F c w u b' p' where
  body := L.body
  valid := L.valid
  work f := (L.work f).trans hw
  calls f := (L.calls f).trans hc

variable (main : GI.CFSG) (y : Track.Ticket F e)
    (U : Space F c w u N e)
    (P : TablesAt F c w u N (Cost.workFee j b) (Cost.limit j m))
    (fee : ℕ)

def install (hf : fee ≤ Cost.workFee j b) :
    Track.First y.frame y.exact F c w u (Cost.workFee j (exponent e b*13))
      (Cost.limit j (exponent e m*8)) := by
  intro z
  let L := first main y U P fee z
  exact relax L (work_price (e := e) hf (le_refl (Cost.workFee j b)))
    (call_price (e := e) (m := m) (le_refl (Cost.limit j m)))

variable (A D : Monomial)

def explicit (hw : required e ≤ w) (hu : sources e w ≤ u)
    (P : TablesAt F (rules e w A D) w u (Origin.size j w w) (Cost.workFee j b) (Cost.limit j m))
    (hf : fee ≤ Cost.workFee j b) :
    Track.First y.frame y.exact F (rules e w A D) w u (Cost.workFee j (exponent e b*13))
      (Cost.limit j (exponent e m*8)) :=
  install main y (ready F A D hw hu) P fee hf

end Early
end GI.LogSquared.Wide.Focused
end
