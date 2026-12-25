module

public import Isomorphism.LogSquared.CentralRAM.Degree
public import GIMachine.Quartic.Affine.Advance.Projection
public import GIMachine.Quartic.Affine.Advance.Sum

@[expose] public section

/-! # Only the compact map enters the centralizer walk -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.Faithful
open GI.LogSquared.Central (Step shorten commutative semisimple)

def packedRows {G : Type} (l : List G) {m : ℕ} (f : G → Perm m) :=
  Codec.nat.put m ++ (Codec.permutation m).list.put (l.map f)

def emit {U : Subgroup N.G} [U.Normal] (Q : N.LayerMap U) :=
  packedRows N.gens Q.map

def layer (A : Step K Chief.tablePower r) := emit A.val.quotient

theorem short (hd : 5 ≤ d) (A : N.Advance K Chief.tablePower r)
    (Q : N.LayerMap A.layer.group) (h : Q.size ≤ A.slots * Central.band d N.dimension) :
    layer (shorten A Q h) = emit Q := by
  unfold shorten
  rw [dite_eq_left (h.trans (Nat.mul_le_mul_left _ (fits hd _)))]
  rfl

variable [DecidableEq P] [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤))
    (hs : N.action.Simple) (hd : 5 ≤ d)
include hd

omit [DecidableEq P] in
theorem abelian (u : N.AbelianLayer K) :
    layer (commutative (a := Chief.tablePower) (r := r) he u) =
      emit (Central.abelian u he).val :=
  short hd _ _ _

theorem perfect (u : N.PerfectLayer K) (main : CFSG) :
    layer (semisimple (r := r) he hs u main) = emit (Central.perfect u main).val := by
  unfold semisimple
  dsimp only
  rw [short hd]
  generalize_proofs au _ _ _ _ _ eq
  generalize (u.advance (R := r) he hs au).layer = D at *
  subst D
  rfl

end GI.LogSquared.CentralRAM
end
