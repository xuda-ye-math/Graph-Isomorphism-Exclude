module

public import Isomorphism.LogSquared.TupleRAM.Trace

@[expose] public section

/-! # Both outputs of the first successful tuple search -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay Star.Residual
variable {T G X : Type} [Group T] [DecidableEq T] [Group G] [DecidableEq X]
    {B E n m : ℕ} (D : Star.Listing T) (A : Star.Listing G) (φ : G →* T)
    (ho : Function.Surjective φ) (τ : RightAction G (Fin n)) (i : Fin n) (σ : RightAction G X)

variable (u : Star.Listing X)

def pick (m B E : ℕ) :=
  ((options u.elements m).find? (test A τ i σ B E)).getD []

theorem picks (hex : ∃ xs : List X, xs.length ≤ m ∧ Good τ i σ xs B E) :
    (options u.elements m).find? (test A τ i σ B E) =
      some (pick A τ i σ u m B E) := by
  unfold pick
  cases h : (options u.elements m).find? (test A τ i σ B E) with
  | none =>
    obtain ⟨xs,hx,hg⟩ := hex
    exact (List.find?_eq_none.mp h xs (covers u.all xs hx) ((test_iff A τ i σ xs).mpr hg)).elim
  | some xs => rfl

variable [Finite X] (hw : Nat.card X ≤ B)
    (hex : ∃ xs : List X, xs.length ≤ m ∧ Good τ i σ xs B E)

theorem first :
    ∃ h : Good τ i σ (pick A τ i σ u m B E) B E,
      search A τ i σ hw u hex = finish A τ i σ hw (pick A τ i σ u m B E) h := by
  have he := picks A τ i σ u hex
  refine ⟨(test_iff A τ i σ _).mp (List.find?_some he),?_⟩
  unfold Star.Residual.search
  split
  · next e => cases Option.some.inj (he.symm.trans e); rfl
  · next e => rw [he] at e; contradiction

include ho in
theorem outputs :
    let l := pick A τ i σ u m B E
    let C := search A τ i σ hw u hex
    (C.last.image A φ).group = (last τ i σ l).group.map φ ∧
    projected D A φ ho C.chain = (kept D A φ τ i σ l).map (slot A φ τ i σ l) := by
  obtain ⟨h,e⟩ := first A τ i σ u hw hex
  rw [e]
  exact ⟨rfl,finish_links D A φ ho τ i σ hw _ h⟩

end GI.LogSquared.Wide.Wire.TuplePlay
end
