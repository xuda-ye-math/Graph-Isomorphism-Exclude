module

public import GITheory.LogSquared.Exceptional.Classes

@[expose] public section

/-!
# The node action preserves the number of adjacent simple reflections
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

variable {G ι : Type*} [Group G] (D : Datum G ι)

def adjacent (i j : D.simple) : Prop := j ≠ i ∧ D.σ (D.rep j) i ≠ i.val

def valency (i : D.simple) : ℕ := Nat.card {j // adjacent D i j}

def Thin : Prop := ∀ i : D.simple, Nat.card {j // valency D j = valency D i} ≤ 4

theorem thin_of_small [Finite D.simple] (h : Nat.card D.simple ≤ 4) : Thin D :=
  fun _ => (Nat.card_le_card_of_injective _ Subtype.val_injective).trans h

namespace System
variable {D} {A : Subgroup (MulAut G)} (s : System D A)

theorem incidence (a : A) (i j : D.simple) :
    adjacent D (s.action a i) (s.action a j) ↔ adjacent D i j := by
  have e := conjugate_rep D s.perm s.inj s.laws s.sep s.keeps s.normal s.torus s.descent a j i
  let f := roots D s.perm s.inj a
  change D.σ (D.rep (s.action a j)) (f i) = f (D.σ (D.rep j) i) at e
  change (s.action a j ≠ s.action a i ∧ D.σ (D.rep (s.action a j)) (f i) ≠ f i) ↔ _
  rw [e]
  exact and_congr (not_congr (s.action a).injective.eq_iff) (not_congr f.injective.eq_iff)

theorem degree (a : A) (i : D.simple) : valency D (s.action a i) = valency D i :=
  (Nat.card_congr ((s.action a).subtypeEquiv (fun j => (s.incidence a i j).symm))).symm

theorem of_thin [Finite A] [Finite D.simple] (hc : Thin D)
    (hk : Group.IsSolvable s.action.ker) : Group.IsSolvable A :=
  of_classes s.action (valency D) s.degree hc hk

end System

end GI.LogSquared.Exceptional
end

