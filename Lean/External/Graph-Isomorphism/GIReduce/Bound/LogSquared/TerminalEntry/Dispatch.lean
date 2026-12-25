module

public import GIReduce.Bound.LogSquared.TerminalEntry.Fibers

@[expose] public section

/-!
# Dispatching a short table only after both tests have passed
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

open GI.Tables Terminal Equations GI.FiniteAlgebra
variable {L : Type} [Group L] {μ : N.G →* L} {M : GI.Vector.Affine.Frame.{0,0} p P d}
    {x : GI.Vector.Affine.Job M} {seed : x.Seed} {m : ℕ}

variable (D : Descent.Denominator N μ) (i : Subframe N μ M)
    (Z : GI.LogSquared.Affine.Rows seed m) (Y : Fin m → Fin m → M.Raw)
    (fix : M.action.left.ker ≤ Z.action.toPerm.ker)

variable {n bound a b r : ℕ} (T : TablesAt R c l t n bound work calls N μ)
    (hz : M.Bounds n) (hr : Equations.Room (Fintype.card P) m r M.gens.length)
    (hc : r^14 ≤ bound) (hs : M.action.Simple)

def dispatch : Stage R c l t (fun z => Accurate Z Y → x.Good z) work calls := by
  if ok : validateRows D i Z Y = true then
    let E := T i hz (checkedRows D i Z Y ok) (visible_rows D i Z Y fix ok)
      ((table_size Z (Relative.presentation M) Y (Bool.and_eq_true_iff.mp ok).1 hr).trans hc)
    refine ⟨E.body,?_,E.priced⟩
    intro f hf h
    have hE := E.exact f hf
    refine ⟨hE.1.trans (table_exact Z (Relative.presentation M) Y _ hs h),?_⟩
    rw [Nat.card_eq_fintype_card,← sq]
    exact hE.2
  else
    exact Stage.done none fun h => (ok (valid_rows D i Z Y fix h)).elim

variable (B : Linear M R c l t a b)

def comparisons : Stage R c l t
    (fun Y : Fin m × Fin m → M.Clipped => Accurate Z (Equations.grid Y))
    (m^2*a) (m^2*b) :=
  ⟨batch Z B,accurate Z B,batch_price Z B⟩

def displace : Stage R c l t x.Good (m^2*a + work) (m^2*b + calls) :=
  (comparisons Z B).bind fun Y => dispatch D i Z (Equations.grid Y) fix T hz hr hc hs

end GI.LogSquared.Wide.TerminalEntry
end
