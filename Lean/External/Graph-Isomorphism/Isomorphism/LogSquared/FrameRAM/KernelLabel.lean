module

public import Isomorphism.LogSquared.FrameRAM.KernelProgram
public import Isomorphism.LogSquared.FrameRAM.Entry

@[expose] public section

/-! # Small-index conditions on the active labels of a restricted node -/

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

open Subgroup
variable (v : Node) (J : Subgroup v.H)

abbrev repr := v.act.comp J.subtype
theorem repr_inj : Function.Injective (v.repr J) := v.faithful.comp J.subtype_injective
abbrev names := named v.v.P.L (v.v.q.incl.comp J.subtype)
abbrev projection := (perm (v.v.q.incl.comp J.subtype)).toPerm
abbrev symbols := label (v.v.q.incl.comp J.subtype)

theorem sees : Labels (v.names J) (v.projection J) (v.symbols J) :=
  labeled _ _ (v.v.q.injective.comp J.subtype_injective)

variable (B : Finset v.v.P.I) (x : v.v.P.I)

def outside : Subgroup J := if x ∈ B then ⊤ else (v.symbols J x).ker

theorem symbol_bound : Nat.card (v.v.P.T x) ≤ 2^v.z.a :=
  (v.v.P.size x).trans (Nat.pow_le_pow_right (by decide) (v.v.P.cap x))

theorem outside_index : (v.outside J B x).index ≤ 2^v.z.M := by
  rw [outside]
  split
  · rw [index_top];exact Nat.one_le_pow _ _ (by decide)
  rw [index_ker]
  have h := v.z.fits
  exact (card_le_card_group _).trans ((v.symbol_bound x).trans (Nat.pow_le_pow_right
    (by decide) (by omega)))

theorem outside_mem (g : J) :
    g ∈ v.outside J B x ↔ (x ∉ B → v.quiet g.val x) := by
  rw [outside]
  split
  · next h => simp [h]
  · next h => simp only [h,not_false_eq_true,true_implies,MonoidHom.mem_ker];rfl

theorem supported_bound (hb : B.card ≤ 4*v.z.t) :
    Nat.card (supported (v.projection J) (v.symbols J) B) ≤ 2^(4*v.z.t*v.z.a) :=
  LocalGap.supportedSize _ _ _ v.z.t B v.symbol_bound (v.sees J) hb

end Node

end GI.LogSquared.FrameRAM
end
