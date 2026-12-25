module

public import Isomorphism.SingleExponential.Auxiliary.Components.Individual

@[expose] public section

/-!
# Testing the full comparison before splitting it

Test source against target once at the identity and source against
itself over every listed generator. The second part tests membership
in a subgroup, so these finitely many tests suffice even for a very
large permutation group.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.SingleExponential.Components GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open First.Quartic.Inflation BasisRAM

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Fintype X] [DecidableEq X]
    [Ring W] [Algebra (ZMod p) W] [Finite W] (q : Comparison p G X W)

theorem universal_iff : q.goal = Set.univ ↔
    1 ∈ q.goal ∧ ∀ j : Fin q.gens.length, q.gens.get j ∈ solutions q.P q.R q.x.val q.x.val := by
  rw [goal,full_iff _ _ _ _ q.gens q.top]
  apply and_congr_right
  intro _
  constructor
  · exact fun h j => h _ (List.get_mem _ _)
  · intro h g hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    exact h j

end Comparison

namespace Presented

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]
    (h : Presented Γ q)

include h in
theorem universal : Num Γ (fun i => bit ((q i).goal = Set.univ)) := by
  let n := fun i => (q i).gens.length
  have hn := Atom.Probe.count (l := fun i => (q i).gens) (f := fun i => (q i).u) h.labels
  have hg := Atom.Probe.entries (l := fun i => (q i).gens) (f := fun i => (q i).u)
    h.labels h.degree
  have one : Scan.Table Γ (fun i => (q i).u 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i => by simp only [map_one]
  have idTest := h.passes (fun _ => 1) one _ _ h.source h.target
  have b := h.liftFin n
  have test := b.passes (fun z => (q z.1).gens.get z.2) hg _ _ b.source b.source
  have all := allFin (P := fun i j =>
    (q i).gens.get j ∈ solutions (q i).P (q i).R (q i).x.val (q i).x.val) hn test
  exact (bit_and idTest all).congr fun i => congrArg bit (propext (q i).universal_iff.symm)

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components
