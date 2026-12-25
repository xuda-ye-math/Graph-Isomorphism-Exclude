module

public import Isomorphism.LogSquared.FrameRAM.OrderedCells

@[expose] public section

/-! # Read generators of an intersection using the existing subgroup service -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open Coupling GI.RAM.ShortRead
namespace Overlap
variable {G : Type} [Group G] (f : ∀ p : Pair G, p.Reply) (s t : List G)

def query : Pair G := ⟨⟨s,1⟩,⟨t,1⟩⟩

def gens := Solvable.generators (f (query s t)).answer

theorem exact : listGroup (gens f s t) = listGroup s ⊓ listGroup t := by
  have e := (f (query s t)).sound
  have z : (query s t).solutions = RightSet (listGroup s ⊓ listGroup t) 1 := rfl
  rw [z] at e
  unfold gens
  cases h : (f (query s t)).answer with
  | none =>
    rw [h] at e
    have a := mem_rightSet_self (listGroup s ⊓ listGroup t) 1
    rw [← e] at a
    exact False.elim a
  | some c =>
    rw [h] at e
    exact ((rightSet_eq_iff (listGroup c.generators) _ c.rep 1).mp e).1

variable {s t : ∀ i, List (a i).H} {m : ∀ i, (a i).Meets}

abbrev base {v : Node} (μ : v.Meets) := μ (MonoidHom.id v.H) Function.injective_id

theorem read (h : Intersections Γ (a := a) m)
    (hs : PermList Γ (fun i => (s i).map (a i).act))
    (ht : PermList Γ (fun i => (t i).map (a i).act)) :
    PermList Γ (fun i => (gens (base (m i)) (s i) (t i)).map (a i).act) := by
  have u := h (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    (fun i => MonoidHom.id (a i).H) (fun _ => Function.injective_id)
  have e : Scan.Table Γ (fun i => (a i).act 1) :=
    Word.congr (Scan.Table.identity u.width) fun i => by simp only [map_one,id_eq]
  have hw := u.request (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩
    (fun i => query (s i) (t i)) (Word.append hs e) (Word.append ht e)
  exact (Solvable.parts (fun i => (a i).act)
    (fun i => (base (m i) (query (s i) (t i))).answer) u.width hw).1

end Overlap

end Node

end GI.LogSquared.FrameRAM
end
