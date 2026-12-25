module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixLookup

@[expose] public section

/-! # Recover every root representative from the computed last layer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {G K I : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} {U : ∀ i, (G i × K i) →* Perm (n i)}
    {F : ∀ i, ∀ p : Pair (G i × K i), p.Reply}
    {A : ∀ i, Named (G i) (I i)}
    [∀ i, DecidableEq (A i).Frame] [∀ i, DecidableEq (G i)]
    (D : ∀ i, Prefix.Data (A i) (K i)) (N : α → ℕ)
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

abbrev roots (i : α) := (D i).reps ([],[]) none

def RootTests (Γ : Formula.Context α) : Prop :=
  Num ((Γ.bindFin fun i => (roots D i).length).bindFin fun z =>
    (slots (A z.1) (D z.1) (N z.1)).length)
    (fun z => bit (let p := (slots (A z.1.1) (D z.1.1) (N z.1.1)).get z.2
                   p.1 = ([],[]) ∧ p.2 = (roots D z.1.1).get z.1.2))

theorem solve (h : Service Γ U F)
    (last : Table D N Γ U (fun i => saved (A i) (D i) (N i) (F i) (N i)))
    (hr : ∀ i, ([],[]) ∈ (D i).frames)
    (count : Num Γ (fun i => (roots D i).length))
    (test : RootTests D N Γ) :
    Word Γ (fun i => Solvable.reply (U i) ((Prefix.solve (A i) (D i) (N i)).run (F i))) := by
  let S := fun i => saved (A i) (D i) (N i) (F i) (N i)
  let m := fun i => (roots D i).length
  let r := fun z : Σ i, Fin (m i) => (roots D z.1).get z.2
  have data : Table (fun z : Σ i, Fin (m i) => D z.1) (fun z => N z.1)
      (Γ.bindFin m) (fun z => U z.1) (fun z => S z.1) :=
    Archive.Visible.liftFin last m
  apply (h.unionMap (roots D) (fun i => S i ([],[])) count ?_).congr
  · intro i
    rw [Prefix.solve,Query.run_bind,Query.run]
    rfl
  have rd := Table.seek _ _ data (fun _ => ([],[])) (fun z => hr z.1)
    (fun _ => Nat.zero_le _) (fun z y => decide (y = r z))
    (fun z => ⟨r z,List.get_mem _ _,decide_eq_true rfl⟩)
    ((show Num _ _ from test).congr (by intro z; simp only [decide_eq_true_eq]; rfl))
  apply rd.congr
  intro z
  have eq : ((roots D z.1).find? (fun y => decide (y = r z))) = some (r z) := by
    cases e : (roots D z.1).find? (fun y => decide (y = r z)) with
    | none => exact False.elim (List.find?_eq_none.mp e (r z) (List.get_mem _ _) (decide_eq_true rfl))
    | some y =>
      have hy := List.find?_some e
      exact congrArg some (of_decide_eq_true hy)
  change Solvable.reply (U z.1) (((roots D z.1).find? _).bind _) = _
  rw [eq]
  rfl

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
