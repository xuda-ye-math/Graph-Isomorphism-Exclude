module

public import GIReduce.Bound.LogSquared.TerminalEntry.Envelope
public import GIReduce.Bound.LogSquared.VisibleTable.Match
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative.Tables
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Embedding

@[expose] public section

/-!
# The root presentation services every visible subframe
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.TerminalEntry
open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Vector.Homogeneous GI.FiniteAlgebra.Transport
open Track GI.Faithful.Ordinary.Frame.Mixed
open GI.Vector.Homogeneous.Relative GI.Faithful.Ordinary.Frame.Quartic.Threshold
variable {d e p u w v l t work calls : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u} (S : A.LiftList C)
open Focused

open GI.Tables Terminal
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}

def scope (i : Subframe N μ M) : Fixed.Scope (presentation N) M.G where
  embed := i.into
  back := Lift.back (presentation M) (presentation N) i.into
  inverse := Lift.inverse (presentation M) (presentation N) i.into i.inj
  gens := M.gens
  generated := M.generated

abbrev TablesAt (R : Frame j) (c : Rules) (l t n limit work calls : ℕ)
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (μ : N.G →* L) :=
  ∀ {M : GI.Vector.Affine.Frame.{0,0} p P d} (i : Subframe N μ M), M.Bounds n →
    ∀ x : Tables.Input M.G, Visible (μ.comp i.into) x → x.measure (presentation M) ≤ limit →
      Focused.Match R c l t work calls (Fintype.card P) x

variable {bound : ℕ} {T : Hint d (presentation N) μ}
    (h : Gateway T R c l t bound) (fee : ℕ) (main : GI.CFSG)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ l+1)
    (r : Rates) (hd : 5 ≤ d) (env : OneSided.Envelope (presentation N) d bound)
    (hw : Hierarchy.price .work r bound fee ≤ work) (hq : Hierarchy.price .calls r bound fee ≤ calls)

include h main he hd env hw hq in
def tables (n : ℕ) : TablesAt R c l t n bound work calls N μ := by
  intro M i _ x hv hx
  have hn : x.rows ≤ bound := by have := (x.header (presentation M)).trans hx; omega
  exact VisibleTable.matched (scope i) h fee i.full main he r hd (Nat.le_add_right _ _)
    x hv hn env hw hq

end GI.LogSquared.Wide.TerminalEntry
end
