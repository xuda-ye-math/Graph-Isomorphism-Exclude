module

public import GIReduce.Position.Batches.Mixed.Only
public import GIReduce.Position.Batches.Mixed.Outer

@[expose] public section

/-!
# Rules for the recursive-question invariant

Only the first stage of a cell can call the vector solver. The later
intersection stages and the outer subset solver need no recursive
invariant. The proofs cover every continuation of every request.
-/

namespace GI.Position.Batches.Mixed.Only

open Tables.Subset

variable {Q R S α β γ : Type*} {A : Q → Type*} {B : R → Type*} {C : S → Type*}

theorem chain {P : Q ⊕ R ⊕ S → Prop} (p : Query A α) (m : α → Query B β) (n : β → Query C γ)
    (hp : Only (fun q => P (.inl q)) p) (h : ∀ q, P (.inr q)) :
    Only P (Stages.chain p m n) := by
  rw [Stages.chain]
  apply Only.bind
  · exact hp.substitute (fun _ hq => ⟨hq,fun _ => trivial⟩)
  intro x
  apply Only.bind
  · exact any_substitute (m x) (fun _ => ⟨h _,fun _ => trivial⟩)
  exact fun y => any_substitute (n y) (fun _ => ⟨h _,fun _ => trivial⟩)

theorem assemble {L : Type*} [Group L] (qs : List (GeneratorCoset L))
    (work : GeneratorCoset L → Query A (Result L)) {P : Q → Prop}
    (h : ∀ q, Only P (work q)) : Only P (Batches.assemble qs work) := by
  rw [Batches.assemble]
  exact (any_substitute _ h).bind (fun _ => trivial)

theorem grid {I L : Type*} [DecidableEq I] {Q : I → Type*} {D : ∀ i, Q i → Type*}
    (ids : List I) (work : ∀ i, I → Query (D i) (Result L))
    {P : (Σ i, Q i) → Prop} (h : ∀ i j, Only (fun q => P ⟨i,q⟩) (work i j)) :
    Only P (Grid.grid ids work) := by
  rw [Grid.grid]
  refine (any_substitute _ (fun u => ?_)).bind (fun _ => trivial)
  exact (h u.1 u.2).substitute (fun _ hq => ⟨hq,fun _ => trivial⟩)

theorem link {A : Q → Type} {B : R → Type} (p : Query A α) (k : α → Query B β)
    {P : Q ⊕ R → Prop} (h : Only (fun q => P (.inl q)) p) (hr : ∀ r, P (.inr r)) :
    Only P (Mixed.link p k) := by
  rw [Mixed.link]
  apply Only.bind
  · exact h.substitute (fun _ hq => ⟨hq,fun _ => trivial⟩)
  · exact fun x => any_substitute (k x) (fun _ => ⟨hr _,fun _ => trivial⟩)

end GI.Position.Batches.Mixed.Only
