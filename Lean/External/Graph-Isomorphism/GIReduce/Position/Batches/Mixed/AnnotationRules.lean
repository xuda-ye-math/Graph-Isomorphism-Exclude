module

public import GIReduce.Position.Batches.Mixed.Annotated
public import GIReduce.Position.Batches.Mixed.Rules

@[expose] public section

/-!
# Propagating the job annotations through the table solver

These combinators preserve the order of requests and attach data at
the first stage of each cell, where the job and its generator list are
both available.
-/

namespace GI.Position.Batches.Mixed.Annotated

open Tables.Subset

variable {Q R S α β γ : Type*} {A : Q → Type*} {B : R → Type*} {C : S → Type*}

def chain {P : Q ⊕ R ⊕ S → Type*} (p : Query A α) (m : α → Query B β) (n : β → Query C γ)
    (hp : Annotated (fun q => P (.inl q)) p) (h : ∀ q, P (.inr q)) :
    Annotated P (Stages.chain p m n) := by
  unfold Stages.chain
  apply bind
  · intro x
    apply bind
    · intro y
      apply any_substitute
      exact fun _ => ⟨h _,fun _ => PUnit.unit⟩
    · apply any_substitute
      exact fun _ => ⟨h _,fun _ => PUnit.unit⟩
  · refine substitute (P := fun q => P (.inl q)) ?_ _ hp
    exact fun _ hq => ⟨hq,fun _ => PUnit.unit⟩

def assemble {L : Type*} [Group L] (qs : List (GeneratorCoset L))
    (work : GeneratorCoset L → Query A (Result L)) {P : Q → Type*}
    (h : ∀ q, Annotated P (work q)) : Annotated P (Batches.assemble qs work) := by
  unfold Batches.assemble
  apply bind
  · exact fun _ => PUnit.unit
  · exact any_substitute _ h

def grid {I L : Type*} [DecidableEq I] {Q : I → Type*} {D : ∀ i, Q i → Type*}
    (ids : List I) (work : ∀ i, I → Query (D i) (Result L))
    {P : (Σ i, Q i) → Type*} (h : ∀ i j, Annotated (fun q => P ⟨i,q⟩) (work i j)) :
    Annotated P (Grid.grid ids work) := by
  unfold Grid.grid
  apply bind
  · exact fun _ => PUnit.unit
  · apply any_substitute
    intro u
    unfold Grid.atCell
    refine substitute (P := fun q => P ⟨u.1,q⟩) ?_ _ (h u.1 u.2)
    exact fun _ hq => ⟨hq,fun _ => PUnit.unit⟩

def link {A : Q → Type} {B : R → Type} (p : Query A α) (k : α → Query B β)
    {P : Q ⊕ R → Type*} (h : Annotated (fun q => P (.inl q)) p) (hr : ∀ r, P (.inr r)) :
    Annotated P (Mixed.link p k) := by
  unfold Mixed.link
  apply bind
  · intro x
    apply any_substitute
    exact fun _ => ⟨hr _,fun _ => PUnit.unit⟩
  · refine substitute (P := fun q => P (.inl q)) ?_ _ h
    exact fun _ hq => ⟨hq,fun _ => PUnit.unit⟩

def link_second {A : Q → Type} {B : R → Type} (p : Query A α) (k : α → Query B β)
    {P : Q ⊕ R → Type*} (hl : ∀ q, P (.inl q))
    (h : ∀ x, Annotated (fun q => P (.inr q)) (k x)) : Annotated P (Mixed.link p k) := by
  unfold Mixed.link
  apply bind
  · intro x
    refine substitute (P := fun q => P (.inr q)) ?_ _ (h x)
    exact fun _ hq => ⟨hq,fun _ => PUnit.unit⟩
  · apply any_substitute
    exact fun _ => ⟨hl _,fun _ => PUnit.unit⟩

end GI.Position.Batches.Mixed.Annotated
