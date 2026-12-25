module

public import Isomorphism.LogSquared.WideRAM.Phase

@[expose] public section

/-!
# Size bounds for both ports of a local question

The local maximum covers the parent measure and the short request.
Only one diagonal payload can follow the top packet.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful
variable {α : Type} {Γ : Context α} {d D s : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback

namespace Phase

variable (x : Phase)

theorem seen : Deck.Available (fun y => ∃ z : Phase, z.deck = y) := by
  intro α Γ z h hw
  choose t ht using h
  have eq : z = fun i => (t i).deck := funext fun i => (ht i).symm
  subst z
  unfold Deck.input CoreRAM.expanded CoreRAM.header at hw
  exact play (y := t) (Labels.readNat (Labels.readNat hw).2).2

theorem body : x.deck.body.length ≤ 2*x.N+1 := by
  change (Codec.nat.put x.m ++ x.r.encode).length ≤ _
  rw [List.length_append,Codec.nat_length,N,Short.measure]
  omega

theorem count : x.log.length ≤ 2 := by
  have q := (ask_cost x.r x.h x.f x.z x.good).2
  rw [log,List.length_cons,extra,List.length_map]
  exact Nat.succ_le_succ q

theorem project_size : x.project.length ≤ 2*x.N+2 := by
  have h : x.r.topQuestion.measure ≤ x.N := x.r.top_le.trans (le_max_right _ _)
  rw [project,List.length_cons,ShortRead.Second.project,List.length_append,Codec.nat_length]
  unfold TopQuestion.measure at h
  omega

theorem payload_size (y : AtDegree x.d x.r.squareDegree) :
    y.val.payload.encode.length ≤ x.N^15 := by
  have hs := y.val.compressed_size y.val.compact
  rw [y.property] at hs
  exact (Nat.le_add_left _ 16).trans (hs.trans ((Nat.pow_le_pow_left x.r.square_le 5).trans
    ((pow_mul x.r.measure 3 5).symm.le.trans (Nat.pow_le_pow_left (le_max_right _ _) _))))

def limit := 2*x.N+2+(x.N^15+1)

theorem questions (z : Bits × Bits) (hz : z ∈ x.log) : z.1.length ≤ x.limit := by
  rcases List.mem_cons.mp hz with rfl | ht
  · exact x.project_size.trans (Nat.le_add_right _ _)
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
  exact (Nat.add_le_add_right (x.payload_size y) 1).trans (Nat.le_add_left _ _)

end Phase

end GI.LogSquared.Wide.Wire
end
