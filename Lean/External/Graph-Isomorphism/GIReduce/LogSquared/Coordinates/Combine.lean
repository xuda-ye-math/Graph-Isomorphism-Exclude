module

public import GIReduce.LogSquared.Coordinates.Extra

@[expose] public section

/-!
# Selecting a quotient while retaining both input label fields
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

namespace Combine
variable (A B : Pieces E V)

def chosen (useNew : Bool) : Pieces E V := if useNew then B else A

def index : ∀ u, A.I × B.I → (chosen A B u).I
  | false => Prod.fst
  | true => Prod.snd

def attach (useNew : Bool) (ha : Nonempty A.I) (hb : Nonempty B.I) : Pieces E V where
  I := A.I × B.I
  W i := (chosen A B useNew).W (index A B useNew i)
  q i := (chosen A B useNew).q (index A B useNew i)
  onto i := (chosen A B useNew).onto _
  joint := by
    intro x y he
    cases useNew
    · obtain ⟨b⟩ := hb
      exact A.joint (funext fun a => congrFun he (a,b))
    · obtain ⟨a⟩ := ha
      exact B.joint (funext fun b => congrFun he (a,b))

theorem inhabited [Nontrivial V] : Nonempty A.I := by
  by_contra hn
  obtain ⟨x,y,hxy⟩ := exists_pair_ne V
  exact hxy (A.joint (funext fun i => False.elim (hn ⟨i⟩)))

variable {W : Type} [AddCommGroup W] [Module E W]
    (C D : Pieces E W) (e : V ≃ₗ[E] W)

def vanishes (i : A.I) (x : V) : Prop := A.q i x = 0

theorem carry {p q : Bool} (h : p = q) (ha : Nonempty A.I) (hb : Nonempty B.I)
    (hc : Nonempty C.I) (hd : Nonempty D.I) (a : A.I) (b : B.I) (c : C.I) (d : D.I)
    (f : ∀ x, A.q a x = 0 → C.q c (e x) = 0) (g : ∀ x, B.q b x = 0 → D.q d (e x) = 0)
    (x : V) :
    vanishes (attach A B p ha hb) (a,b) x → vanishes (attach C D q hc hd) (c,d) (e x) := by
  subst q
  cases p
  · exact f x
  · exact g x

end Combine
end

end GI.LogSquared.Coordinates

