module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cases

@[expose] public section

/-!
# Case analysis for lists with a multiplication table
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme


variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)]

structure LocalTable (Γ : Context α) (s : ∀ i, List (G i)) : Prop where
  length : Num Γ (fun i => (s i).length)
  unit : Spectral.At Γ s (fun _ => 1)
  multiply : ∀ x y : ∀ i, G i, Spectral.At Γ s x → Spectral.At Γ s y →
    Spectral.At Γ s (fun i => x i * y i)

namespace LocalTable

theorem congr {s t : ∀ i, List (G i)} (h : LocalTable Γ s) (e : ∀ i, s i = t i) :
    LocalTable Γ t := by
  rw [← funext e]
  exact h

theorem identity {s : ∀ i, List (G i)} (e : ∀ i, s i = [1]) : LocalTable Γ s := by
  have one : Spectral.At Γ (fun i => [(1 : G i)]) (fun _ => 1) :=
    ⟨fun _ => ⟨0,Nat.zero_lt_one⟩,Num.const _ 0,fun _ => rfl⟩
  refine congr (s := fun i => [(1 : G i)]) ?_ (fun i => (e i).symm)
  refine ⟨Num.const _ 1,one,?_⟩
  intro x y hx hy
  obtain ⟨k,_,hk⟩ := hx
  obtain ⟨j,_,hj⟩ := hy
  apply one.congr
  intro i
  have u : x i = 1 := List.mem_singleton.mp (List.mem_iff_get.mpr ⟨k i,hk i⟩)
  have v : y i = 1 := List.mem_singleton.mp (List.mem_iff_get.mpr ⟨j i,hj i⟩)
  rw [u,v,one_mul]

theorem split {s : ∀ i, List (G i)} {P : α → Prop}
    (hp : Num Γ (fun i => bit (P i)))
    (yes : LocalTable (Γ.reindex (@Subtype.val α P)) (fun i => s i.val))
    (no : LocalTable (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => s i.val)) :
    LocalTable Γ s := by
  refine ⟨cases_word hp yes.length no.length,casesAt hp yes.unit no.unit,?_⟩
  intro x y hx hy
  apply casesAt hp
  · exact yes.multiply _ _ (hx.weaken (e := @Subtype.val α P) ⟨id,fun _ _ => rfl⟩)
      (hy.weaken (e := @Subtype.val α P) ⟨id,fun _ _ => rfl⟩)
  exact no.multiply _ _ (hx.weaken (e := @Subtype.val α (fun i => ¬ P i)) ⟨id,fun _ _ => rfl⟩)
    (hy.weaken (e := @Subtype.val α (fun i => ¬ P i)) ⟨id,fun _ _ => rfl⟩)

end LocalTable
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
