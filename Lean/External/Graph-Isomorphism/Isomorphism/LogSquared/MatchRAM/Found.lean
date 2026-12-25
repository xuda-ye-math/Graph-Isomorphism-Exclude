module

public import Isomorphism.LogSquared.MatchRAM.Scan
public import GIReduce.LogSquared.Tables.Dispatch

@[expose] public section

/-! # Identifying the exact dependent result returned in the large-order branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Star

private theorem found_value {A : Type} {P : A → Prop} (x : Option A)
    (f : x = none → Subtype P) (g : ∀ a, x = some a → Subtype P)
    (hn : x ≠ none) (hg : ∀ a h, (g a h).val = a) :
    x = some ((Option.casesOn (motive := fun t => x = t → Subtype P) x f g rfl).val) := by
  cases x with
  | none => contradiction
  | some a => exact congrArg some (hg a rfl).symm

private theorem carried {A : Type} {P : A → Prop} {x y : Option A} (f : x = y → Subtype P)
    (e : y = x) (p : x = x) :
    Eq.ndrec (motive := fun t => x = t → Subtype P) f e p = f e.symm := by
  cases e
  rfl

theorem found {T : Type} [Group T] [Finite T] [DecidableEq T]
    [IsSimpleGroup T] [Group.IsPerfect T] {n B d : ℕ} (D : Listing T)
    (τ : RightAction T (Fin n)) (i : Fin n) (main : CFSG)
    (ha : ¬ Simple.NaturalAlternating T) (hd : EmbedsSym d T)
    (hc : d^orderPower ≤ B) (ht : τ.Transitive) (hn : B < n) :
    Models.scan (distinct D).elements =
      some (Star.model D τ i main ha hd hc ht hn).val := by
  rw [Star.model.eq_def]
  apply found_value
  · intro e
    have hv := scan_spec main ha (distinct D).all (distinct_size D)
    rw [e] at hv
    have hu : Cheap T := hv
    exact hn.not_ge ((orbit_size τ i ht).trans ((hu hd).trans hc))
  · intro a h
    rw [carried]

end GI.LogSquared.Wide.Wire.MatchPlay
end
