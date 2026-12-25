module

public import GIReduce.Bound.LogSquared.TerminalEntry.LocalSize

@[expose] public section

/-!
# Principal translation and the two outcomes of the silent scan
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

open GI.Vector.Source
variable {n bound a b : ℕ} (D : Descent.Denominator N μ)
    (T : TablesAt R c l t n bound work calls N μ) (fee : ℕ) (main : GI.CFSG)
    (hd : d ≤ n) (hc : width n ^ 14 ≤ bound)
    (i : Subframe N μ M) (x : GI.Vector.Affine.Job M) (hb : M.Bounds n)
    (hs : M.action.Simple) (B : Linear M R c l t a b)

def translate (y : M.V) (h : x.origin = some y) : Stage R c l t x.Good a b := by
  let K : Stage R c l t (fun z : M.Clipped => GI.Tables.Exact z.data
      {g | M.action.act g y = x.target+y}) a b :=
    ⟨B.compare y (x.target+y),B.exact _ _,B.priced _ _⟩
  exact K.map GI.Vector.Affine.Frame.Clipped.data fun z hz =>
    ⟨hz.trans (x.linear_fiber h).symm,z.short⟩

def alternative (h : ¬ GI.Vector.Affine.Principal M.action x.f) (z : x.Reply ⊕ x.Seed) :
    Stage R c l t x.Good (total (width n) a work fee) (count (width n) b calls) := by
  cases z with
  | inl y => exact Stage.done y.answer ⟨y.correct,y.short⟩
  | inr y =>
    let Z := GI.LogSquared.Affine.prepare y hs h main
    have hr := displacement_room Z hb hd
    have hl := Nat.pow_le_pow_left (Nat.le_of_succ_le hr.rows) 2
    let Q := displace D i Z.rows (fixed_prepared y hs h main) T hb hr hc hs B
    refine (Q.charge fee).widen ?_ ?_
    · unfold total
      rw [← Nat.add_assoc,← Nat.add_assoc]
      have ha := Nat.mul_le_mul_right a hl
      omega
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right b hl) calls).trans (Nat.le_add_left _ _)

end GI.LogSquared.Wide.TerminalEntry
end
