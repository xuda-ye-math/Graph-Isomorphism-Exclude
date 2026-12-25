module

public import Isomorphism.LogSquared.MinimalRAM.Cover

@[expose] public section

/-! # Totalizing a proposed action before forming the quotient morphism -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



namespace Block

variable {G T : Type} [Group G] [Group T] {m : ℕ} (D : Block G T m)

variable (f : G →* G)

def Safe := D.H.map f ≤ D.H

def use : G →* G := if D.Safe f then f else MonoidHom.id _

theorem safe {x : G} (h : x ∈ D.H) : D.use f x ∈ D.H := by
  unfold use
  split
  · rename_i a
    exact a ⟨_,h,rfl⟩
  · exact h

def move : D.X →* D.X where
  toFun x := D.lift (D.use f (D.unpack x))
  map_one' := by
    apply D.inject
    rw [map_one,map_one,D.from_lift (one_mem _)]
  map_mul' x y := by
    apply D.inject
    have l := D.safe f (x := D.unpack x) (D.pack.symm x).property
    have r := D.safe f (x := D.unpack y) (D.pack.symm y).property
    rw [map_mul D.unpack x y,map_mul (D.use f),D.from_lift (mul_mem l r),
      map_mul,D.from_lift l,D.from_lift r]

theorem unpack_move (x : D.X) :
    D.unpack (D.move f x) = D.use f (D.unpack x) :=
  D.from_lift (D.safe f (x := D.unpack x) (D.pack.symm x).property)

def Stable := ∀ x, D.q x = 1 → D.q (f x) = 1

theorem acts (h : D.Stable f) :
    D.cover.denominator ≤ (D.cover.project.comp (D.move f)).ker := by
  intro (x : D.X) hx
  change D.cover.project (D.move f x) = 1
  apply D.read_inj
  rw [D.read_project,D.unpack_move,map_one]
  have a : D.q (D.unpack x) = 1 := congrArg Subtype.val (show D.ep x = 1 from hx)
  unfold use
  split
  · exact h _ a
  · exact a

def arrow (h : D.Stable f) : Morphism D.cover D.cover where
  map := D.cover.descend _ (D.acts f h)
  pairs := D.cover.generators.map (fun y => (y,D.move f y))
  first := by rw [List.map_map]; exact List.map_id _
  respects := by
    intro p hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    rfl

end Block

end GI.LogSquared.MinimalRAM
end
