module

public import Isomorphism.LogSquared.MatchRAM.Found
public import Isomorphism.LogSquared.ClassRAM.Order

@[expose] public section

/-! # Executing the recognition step of Star.dispatch on actual point images -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Star

def listed {T : Type} [Group T] [DecidableEq T] {k : ℕ} (D : Listing T)
    (f : T →* Perm k) (inj : Function.Injective f) : Deck :=
  ⟨T,inferInstance,inferInstance,k,f,inj,(distinct D).elements,(distinct D).all⟩

variable {T : α → Type} [∀ i, Group (T i)] [∀ i, DecidableEq (T i)]
    {k : α → ℕ} {f : ∀ i, T i →* Perm (k i)}

theorem input (hk : Num Γ k) (inj : ∀ i, Function.Injective (f i))
    (D : ∀ i, Listing (T i)) (g : PermList Γ (fun i => (D i).elements.map (f i))) :
    Ready Γ (fun i => listed (D i) (f i) (inj i)) :=
  ⟨hk,ClassPlay.distinct_rows hk inj D g⟩

variable [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    {n B d : α → ℕ}

theorem recognition (hk : Num Γ k) (inj : ∀ i, Function.Injective (f i))
    (D : ∀ i, Listing (T i)) (g : PermList Γ (fun i => (D i).elements.map (f i)))
    (τ : ∀ i, RightAction (T i) (Fin (n i))) (p : ∀ i, Fin (n i)) (main : CFSG)
    (ha : ∀ i, ¬ Simple.NaturalAlternating (T i)) (hd : ∀ i, EmbedsSym (d i) (T i))
    (hc : ∀ i, d i ^ orderPower ≤ B i) (ht : ∀ i, (τ i).Transitive) (hn : ∀ i, B i < n i) :
    Word Γ (fun i => answerCode
      (Star.model (D i) (τ i) (p i) main (ha i) (hd i) (hc i) (ht i) (hn i)).val) := by
  have w := input hk inj D g
  have e := fun i => found (D i) (τ i) (p i) main (ha i) (hd i) (hc i) (ht i) (hn i)
  have h := scan w
  apply (h.drop (Num.const Γ 1)).congr
  intro i
  change (resultCode (Models.scan (distinct (D i)).elements)).drop 1 = _
  rw [e]
  rfl

end GI.LogSquared.Wide.Wire.MatchPlay
end
