module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixLayer

@[expose] public section

/-! # Bound each cached reply by its static first atom and one short answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

section Cache
variable {G K I : Type} [Group G] [Group K] (A : Named G I)
    (D : Prefix.Data A K) (N : ℕ) (f : ∀ p : Pair (G × K), p.Reply)
    [DecidableEq A.Frame] [DecidableEq G]

variable {m : ℕ} (u : (G × K) →* Perm m)

def initial (p : A.Frame × G) :=
  Solvable.reply u (Prefix.atom A D p.1 none p.2)

def allowance (p : A.Frame × G) :=
  initial A D u p ++ Codec.nat.put (replyWidth m)

def entry (d : ℕ) (p : A.Frame × G) :=
  Solvable.reply u (saved A D N f d p.1 p.2)

theorem entry_le (hu : Function.Injective u) (d : ℕ) (p : A.Frame × G)
    (hp : p ∈ slots A D N) :
    (entry A D N f u d p).length ≤ (allowance A D u p).length := by
  rw [entry,stored_entry A D N f d p hp,allowance,List.length_append,Codec.nat_length]
  split
  · rw [Prefix.cell,Query.run_bind,Query.visit_run]
    let l := D.indices.map fun i =>
      (Prefix.localPlan A D d (previous A D N f d) p.1 p.2 i).run f
    have b := small f (Prefix.atom A D p.1 none p.2) l u hu l.length le_rfl
    rw [List.take_length] at b
    exact b.trans (Nat.add_le_add_left (Nat.le_succ _) _)
  · exact Nat.le_add_left_of_le (Nat.succ_pos _)

end Cache

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
