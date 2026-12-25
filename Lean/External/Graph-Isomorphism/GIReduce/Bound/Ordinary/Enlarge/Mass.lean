module

public import GIReduce.Bound.Ordinary.Enlarge.Minimal
public import GITheory.Group.Height.Components

@[expose] public section

/-!
# Total mass after restoring one membership constraint

An individual column may use a different minimal source to prove
its potential drop. For total mass we charge a distinct original
row to each occupied class and do not reuse a minimal source.
-/

namespace GI.Faithful.Linked.Presented

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

open GI.Height

theorem charge (p : x.grouped.Slots → ℕ) (b : Fin k → ℕ)
    (empty : ∀ t, p (.inr t) = 0)
    (paid : ∀ a : x.grouped.active, ∀ i : Fin k, x.labels.label i = a.val → p (.inl a) ≤ b i) :
    ∑ a, p a ≤ ∑ i, b i := by
  choose rep hr using x.label_onto
  have hi : Function.Injective rep := fun i j he => Subtype.ext
    ((hr i).symm.trans ((congrArg x.labels.label he).trans (hr j)))
  rw [Fintype.sum_sum_type,Finset.sum_eq_zero (fun t _ => empty t),add_zero]
  exact Finset.sum_le_sum_of_injOn rep hi.injOn (Finset.subset_univ _)
    (fun a _ => paid a _ (hr a)) (fun _ _ _ => Nat.zero_le _)

variable [Finite G] (z : GeneratorCoset x.grouped.P.hull)

theorem frame_mass :
    ∑ a, mass ((x.grouped.frame z).Part a) ≤ ∑ i, mass (x.Source i) := by
  have h : ∑ a, mass (x.grouped.Column a) ≤ ∑ i, mass (x.Source i) := by
    apply x.charge
    · intro t
      have := x.grouped.dummy t
      exact mass.zero _
    intro a i hi
    obtain ⟨f,hf⟩ := x.grouped_factor a i hi
    exact mass.image f hf
  exact (x.grouped.numbering.symm.sum_comp (fun a => mass (x.grouped.Column a))).le.trans h

theorem frame_mass_le (b : Fin k → ℕ) (hb : ∀ i, mass (x.Source i) ≤ b i) :
    ∑ a, mass ((x.grouped.frame z).Part a) ≤ ∑ i, b i :=
  (x.frame_mass z).trans (Finset.sum_le_sum (fun i _ => hb i))

end GI.Faithful.Linked.Presented
