module

public import Isomorphism.LogSquared.CentralRAM.Evaluate

@[expose] public section

/-! # The adjoint roster of a commutative layer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000
namespace Abelian
open GI.FiniteAlgebra.Transport
variable (U : N.AbelianLayer K)

abbrev xs := asMembers U.upper.group U.upper.gens U.upper.generated
abbrev cap (N : Frame.{0,0,0} p P d) := N.dimension^2

abbrev tensorEq (N : Frame.{0,0,0} p P d) :
    DecidableEq (N.action.operators ≃ₗ[ZMod p] N.action.operators) := by
  have : Finite (Module.End (ZMod p) N.V) :=
    Finite.of_injective (fun T : Module.End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  exact Central.equality N.opData

def representatives :=
  let _ := tensorEq N
  Central.representatives N.action U.upper.group (xs U) (cap N)

theorem bound [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤)) :
    Nat.card (N.action.projected U.upper.group).range ≤ cap N := by
  have h := (U.size he).trans (N.action.slotDegree_le _)
  rw [← N.dimension_eq] at h
  exact h

theorem length [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤)) :
    (representatives U).length ≤ cap N :=
  let _ := tensorEq N
  Central.length _ _ _ _ (asMembers_generated _ _ _) (bound U he)

variable {ι δ m : α → ℕ} [∀ i, Fact (ι i).Prime] {Y : α → Type} [∀ i, Fintype (Y i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (ι i) (Y i) (δ i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
variable [∀ i, Nontrivial (M i).V]
    (he : ∀ i, IsField ((M i).action.intertwiners ⊤))
    {H : ∀ i, (M i).NormalNode} (A : ∀ i, (M i).AbelianLayer (H i))
    (ha : PermList Γ (fun i => (A i).upper.gens.map (u i)))

include h v he ha

theorem reps : PermList Γ (fun i =>
    (representatives (A i)).map ((u i).comp (A i).upper.group.subtype)) := by
  let _ : ∀ i, DecidableEq ((M i).action.operators ≃ₗ[ZMod (ι i)] (M i).action.operators) :=
    fun i => tensorEq (M i)
  have t : Num Γ (fun i => cap (M i)) := (h.dimension.mul h.dimension).congr fun i => (sq _).symm
  apply stages (G := fun i => (A i).upper.group) (X := fun i =>
      ((M i).action.projected (A i).upper.group).range)
    (fun i => SmallImage.regular ((M i).action.projected (A i).upper.group))
    (fun _ => 1) (fun i => (u i).comp (A i).upper.group.subtype)
    (fun i => xs (A i)) h.degree t _ (fun i => length (A i) (he i))
    (compare h v (fun i => (A i).upper.group))
  apply Word.congr ha
  intro i
  apply congrArg (Codec.permutation (m i)).list.put
  change (A i).upper.gens.map (u i) = (xs (A i)).map ((u i).comp (A i).upper.group.subtype)
  rw [xs,asMembers,List.map_map]
  exact (List.attach_map_val (l := (A i).upper.gens) (f := u i)).symm

end Abelian

end GI.LogSquared.CentralRAM
end
