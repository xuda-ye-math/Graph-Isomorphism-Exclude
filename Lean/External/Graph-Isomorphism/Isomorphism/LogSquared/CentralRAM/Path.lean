module

public import Isomorphism.LogSquared.CentralRAM.Position

@[expose] public section

/-! # The forward path stops after at most the squared dimension -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Position
variable (main : GI.CFSG) (r : ℕ) {u : Leaf j} (z : Position u)

def nextFor : Move r z → Position u
  | .finish _ => z
  | .more A => z.child r A

def advance := z.nextFor r (z.chosen main r)
def ended := ∃ y, z.chosen main r = .finish y
def path (k : ℕ) := (advance main r)^[k] z

theorem path_succ (k : ℕ) :
    z.path main r (k+1) = (z.path main r k).advance main r :=
  Function.iterate_succ_apply' _ _ _

theorem terminal (k : ℕ) (hk : z.fuel ≤ k) : (z.path main r k).ended main r := by
  induction k generalizing z with
  | zero =>
    let _ := u.M.dimension_pos_iff.mp u.hn
    exact False.elim ((u.M.action.slotDegree_pos (field u) _).not_ge (z.available.trans hk))
  | succ k ih =>
    rw [path,Function.iterate_succ_apply]
    cases e : z.chosen main r with
    | finish y =>
      have fix : z.advance main r = z := by rw [advance,e]; rfl
      rw [fix,Function.iterate_fixed fix]
      exact ⟨y,e⟩
    | more A =>
      rw [advance,e]
      exact ih (z.child r A) (by change z.fuel - 1 ≤ k; omega)

def atExit {K : u.M.NormalNode} : Exit u.M K r → Bits
  | .packed B => true :: packedRows u.M.gens B.val.map
  | .restrict C => false :: record u.u C.toRestriction

def opcode : Move r z → Bits
  | .finish y => true :: atExit (u := u) r y
  | .more A => false :: pair (gens u.u A.val.next) (layer A)

def written := z.opcode r (z.chosen main r)
def state := gens u.u z.node
def answer := atExit (u := u) r (z.result main r)

theorem stopped (y) (e : z.chosen main r = .finish y) :
    z.written main r = true :: z.answer main r := by
  rw [written,answer,unfold_result,e]
  rfl

end Position

end GI.LogSquared.CentralRAM
end
