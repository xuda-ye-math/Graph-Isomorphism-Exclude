module

public import Isomorphism.LogSquared.FrameRAM.RadicalAdvance

@[expose] public section

/-! # Iterate the actual successful tickets to the vanishing radical power -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open Blocks Blocks.Sections
namespace RadicalPass

variable {a : α → Job} {b : α → ℕ}

theorem finish (hn : Num Γ (fun i => (a i).n))
    (hk : Num Γ (fun i => (a i).limit))
    (hs : PermList Γ (fun i => (a i).seeds.entries.map (a i).act))
    (service : Access Γ a b) :
    ∃ r : ∀ i, Route (a i) (b i),
      Word Γ (fun i => Solvable.reply (a i).act (Route.last r i).answer) := by
  have one : Scan.Table Γ (fun i => (a i).act 1) :=
    Word.congr (Scan.Table.identity hn) fun i =>
      congrArg (Codec.permutation _).put (map_one (a i).act).symm
  have init : Word Γ (fun i => (a i).put 0 (a i).initial) :=
    (Word.bit _ true).append (Word.append hs one)
  obtain ⟨f,law⟩ := BoundedPass.select (Γ := Γ) (S := fun i => (a i).State)
    (N := fun i => (a i).limit) (fun i => (a i).put) (fun i => (a i).Visit (b i))
    (fun _ _ _ r => r.after) (by
      intro β Δ e inc
      exact advance (hn.weaken inc) (service.pull inc))
  exact ⟨f,BoundedPass.run (S := fun i => (a i).State) (fun i => (a i).put)
    (fun i => (a i).initial) (Route.next f) hk init (Node.capacity_num hn (hn.mul hn))
    (fun i _ q => BoundedPass.space (a i).act (a i).faithful q) law⟩

end RadicalPass

end GI.LogSquared.FrameRAM
end
