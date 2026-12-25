module

public import Isomorphism.LogSquared.FrameRAM.Packet
public import Isomorphism.SingleExponential.Auxiliary.Double.Size

@[expose] public section

/-! # A finite word for a cyclic question and the multiplication tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Auxiliary.SingleExponential GI.Position.Batches
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic.Aligned.Common
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

namespace Packet
open BasisRAM
open GI.RAM.Auxiliary.SingleExponential.Double
variable {a : α → Node}

section
variable (v : Node)

abbrev basisAction (j : Fin v.B.m) := operation v.native (v.coefficient j)
abbrev lift (j : Fin v.seeds.length) := operation v.native (v.operator (v.seeds.get j))

def word : Bits :=
  join (join (join (ones v.B.e) (ones v.B.n)) (join (v.put v.left) (v.put v.right)))
    (join (join (GI.RAM.Quartic.Affine.Radical.table v.B.field) (GI.RAM.Quartic.Affine.Radical.table v.scalarBasis))
      (join (series (basisAction v))
        (join ((Codec.permutation v.degree).list.put (v.seeds.map v.act)) (series (lift v)))))
end

structure Read (Γ : Formula.Context α) (a : α → Node) : Prop where
  extension : Num Γ (fun i => (a i).B.e)
  native : Num Γ (fun i => (a i).B.n)
  left : Word Γ (fun i => (a i).put (a i).left)
  right : Word Γ (fun i => (a i).put (a i).right)
  field : Word Γ (fun i => GI.RAM.Quartic.Affine.Radical.table (a i).B.field)
  algebra : Word Γ (fun i => GI.RAM.Quartic.Affine.Radical.table (a i).scalarBasis)
  coeffs : Word Γ (fun i => series (basisAction (a i)))
  seeds : PermList Γ (fun i => (a i).seeds.map (a i).act)
  lifts : Word Γ (fun i => series (lift (a i)))

theorem Read.pack (h : Read Γ a) : Word Γ (fun i => word (a i)) :=
  join_word (join_word (join_word h.extension.ones h.native.ones) (join_word h.left h.right))
    (join_word (join_word h.field h.algebra) (join_word h.coeffs (join_word h.seeds h.lifts)))

theorem read (h : Word Γ (fun i => word (a i))) : Read Γ a := by
  unfold word at h
  obtain ⟨x,y⟩ := read_join h
  obtain ⟨c,d⟩ := read_join x
  obtain ⟨e,n⟩ := read_join c
  obtain ⟨l,r⟩ := read_join d
  obtain ⟨w,z⟩ := read_join y
  obtain ⟨f,b⟩ := read_join w
  obtain ⟨o,g⟩ := read_join z
  obtain ⟨s,t⟩ := read_join g
  exact ⟨e,n,l,r,f,b,o,s,t⟩
end Packet

end Node

end GI.LogSquared.FrameRAM
end
