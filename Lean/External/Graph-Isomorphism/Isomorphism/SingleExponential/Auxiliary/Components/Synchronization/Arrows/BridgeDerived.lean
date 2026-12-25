module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.BridgeDerived
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Table

@[expose] public section

/-!
# Displaying a field-fixing subgroup and a bounded transversal
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Derived

open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches GI.Position.BudgetTest
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart

variable {α : Type} {Γ : Context α} {s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] [∀ i, DecidableEq (H i)]
    (u : ∀ i, H i →* Equiv.Perm (Fin (s i))) (hu : ∀ i, Function.Injective (u i))
    (l : ∀ i, List (H i)) (hl : ∀ i, listGroup (l i) = ⊤)
    (hs : Num Γ s) (hb : Num Γ (fun i => 2 ^ s i))
    (hg : PermList Γ (fun i => (l i).map (u i)))

include hu hs hg in
theorem gensWord :
    PermList Γ (fun i => (gens (u i) (l i)).map (u i)) := by
  apply Word.congr (Atom.Grow.bracket_word hg hg hs)
  intro i
  apply congrArg (Codec.permutation _).list.put
  symm
  dsimp only [gens, NormalList.bracket]
  have hmap := Image.normal_map (RightAction.ofPerm (u i))
    (by simpa using hu i) (List.finRange _) List.mem_finRange (u i) (hu i)
    (Fintype.card_fin _) (l i) (NormalList.commutators (l i) (l i))
  rw [hmap, Atom.Grow.commutators_map, Atom.Grow.bracket]

variable [∀ i, Finite (H i)]

include hu hl hs hb hg in
theorem repsWord :
    PermList Γ (fun i => (reps (s i) (l i)).map (u i)) := by
  classical
  have hcap : Num Γ (fun i => 2 ^ (2 * s i)) :=
    (hb.mul hb).congr fun i => by rw [two_mul, pow_add]
  have hmatch : Seed.Matches Γ (fun i => cosets (commutator (H i)))
      (fun _ => QuotientGroup.mk 1) u :=
    AnchorRAM.Moving.cosetMatches (π := u) hu (fun i => commutator (H i))
      (fun i => gens (u i) (l i)) (fun i => generated (u i) (hu i) (l i) (hl i))
      hs (gensWord u hu l hs hg)
  exact Seed.stages _ _ u l hs hcap hg (fun i => length_le (u i) (hu i) (l i) (hl i)) hmatch

end GI.RAM.Auxiliary.SingleExponential.Components.Derived
