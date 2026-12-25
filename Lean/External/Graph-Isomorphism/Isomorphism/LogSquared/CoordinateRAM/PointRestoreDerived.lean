module

public import GIReduce.LogSquared.Positions.Derived
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Derived

@[expose] public section

/-! # Compute each terminal derived subgroup without changing the permutation domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction
open GI.FiniteAlgebra.Transport GI.LogSquared.Positions
variable {G P : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] {n : α → ℕ}
    (D : ∀ i, GI.Service.Domain (G i) (P i)) (u : ∀ i, G i →* Perm (n i))
    (hu : ∀ i, Function.Injective (u i)) (hn : Num Γ n)
    (hp : Num Γ (fun i => Fintype.card (P i)))

include hu hn hp in
theorem terminal (K : ∀ i, Subgroup (G i)) (s : ∀ i, List (G i))
    (eq : ∀ i, listGroup (s i) = K i)
    (hs : PermList Γ (fun i => (s i).map (u i))) :
    PermList Γ (fun i => (GI.LogSquared.Positions.Terminal.derive (D i) (K i) (s i) (eq i)).map (u i)) := by
  let E := fun i => (D i).restrict (K i)
  let t := fun i => asMembers (K i) (s i) (eq i)
  let v := fun i => (u i).comp (K i).subtype
  have ht : PermList Γ (fun i => (t i).map (v i)) := by
    apply Word.congr hs
    intro i
    apply congrArg (Codec.permutation _).list.put
    dsimp only [t, asMembers]
    rw [List.map_map]
    exact (List.attach_map_val (l := s i) (f := ⇑(u i))).symm
  have k : Num Γ (fun i => Fintype.card (P i) ^ 2) := (hp.mul hp).congr fun _ => (pow_two _).symm
  apply Word.congr (SelectionRAM.derived (fun i => (E i).ρ) (fun i => (E i).points)
    v (fun i => (E i).faithful) (fun i => (E i).covers)
    (fun i => (hu i).comp (K i).subtype_injective) hn hp t ht _ k)
  intro i
  simp only [GI.LogSquared.Positions.Terminal.derive,List.map_map]
  rfl

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
