module

public import Isomorphism.LogSquared.FrameRAM.Branch
public import Isomorphism.LogSquared.FrameRAM.SharedShift

@[expose] public section

/-! # Run a solvable branch on the input numbering -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Branch
variable {b : α → Branch}

theorem solve (h : Node.Data Γ (fun i => (b i).a))
    (l : PermList Γ (fun i => (b i).gens.map (b i).a.act))
    (u : Scan.Table Γ (fun i => (b i).a.act (b i).u)) :
    Word Γ (fun i => (b i).a.output (b i).result) := by
  have inv : Scan.Table Γ (fun i => (b i).a.act (b i).u⁻¹) :=
    Word.congr (u.inv h.degree) fun i =>
      congrArg (Codec.permutation _).put (map_inv (b i).a.act (b i).u).symm
  have d : Leaf.Given Γ (fun i => (b i).leaf) :=
    ⟨h,Word.congr l (fun i => congrArg (Codec.permutation _).list.put (b i).seeds.symm),
      h.move (e := id) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ (fun i => (b i).u⁻¹)
        (fun i => (b i).a.right) inv h.right⟩
  exact sharedShift (fun i => (b i).a.act) (fun i => (b i).K.subtype)
    (fun i => (b i).u) (fun i => (b i).leaf.result) h.degree u d.solve

end Branch

namespace Node
variable {a : α → Node}

theorem Data.solvable (h : Data Γ a) (hs : ∀ i, Group.IsSolvable (a i).H) :
    Solved Γ a := by
  let b : α → Branch := fun i => {
    a := a i, K := ⊤, solvable := by let _ := hs i; infer_instance
    gens := (a i).seeds, generates := (a i).seed_top, u := 1 }
  have one : Scan.Table Γ (fun i => (a i).act 1) :=
    Word.congr (Scan.Table.identity h.degree) fun i =>
      congrArg (Codec.permutation _).put (map_one (a i).act).symm
  refine ⟨fun i => (b i).result, Branch.solve (b := b) h h.seeds one, ?_⟩
  intro i
  rw [(b i).correct]
  exact Set.inter_eq_left.mpr fun _ _ => Subgroup.mem_top _

end Node

end GI.LogSquared.FrameRAM
end
