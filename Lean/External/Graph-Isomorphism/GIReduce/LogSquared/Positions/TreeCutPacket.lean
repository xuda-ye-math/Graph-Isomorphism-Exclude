module

public import GIReduce.LogSquared.Positions.TreeCutFactorExact
public import GIReduce.LogSquared.Positions.StackRows

@[expose] public section

/-!
# A small family of positive stacked comparisons on subgroups of the input group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
open scoped GI.LogSquared.Positions.Mixed.Stack
variable {F K L : Type} [Field F] [Group K] [Group L] {f : K →* L}

structure Packet (F : Type) [Field F] {K L : Type} [Group K] [Group L] (f : K →* L) where
  H : Subgroup K
  seeds : Passive.Seeds H
  n : ℕ
  r : ℕ
  pos : 0 < r
  fit : r ≤ n
  ρ : ProjectiveRight F H (Fin n → F)
  scalar : ∀ g ∈ (f.comp H.subtype).ker, ∃ c : Fˣ, ∀ v, ρ.act g v = (c : F) • v
  x : Stack.Rows F (Fin n → F) r
  y : Stack.Rows F (Fin n → F) r
  hx : Function.Injective x
  hy : Function.Injective y

variable (q : Packet F f)

def packetContext :=
  Stack.context (Fin q.r → F) (Ordinary.normalize q.ρ) (Ordinary.lift_one q.ρ)

def hit := mixedSet (packetContext q).action (End F (Fin q.r → F)) q.x q.y

theorem hit_eq : hit q = {g | q.ρ.subspaces.act q.x.range g = q.y.range} := by
  refine (Stack.exact_set (Ordinary.normalize q.ρ) q.x q.y q.hx q.hy).trans ?_
  ext g
  exact (congrArg (fun W => W = q.y.range)
    (Ordinary.normalize_subspaces q.ρ g q.x.range)).to_iff

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] [Finite F]

def packetSize := finrank (ZMod p) F * (q.r * q.n)

theorem packet_pos : 0 < packetSize q p :=
  Nat.mul_pos (finrank_pos) (Nat.mul_pos q.pos (q.pos.trans_le q.fit))

def packetJob : Passive.Cyclic (ZMod p) K (packetSize q p) (Stack.Reply (hit q)) where
  H := q.H
  incl := q.H.subtype
  injective := q.H.subtype_injective
  seeds := q.seeds
  F := F
  V := Stack.Rows F (Fin q.n → F) q.r
  C := End F (Fin q.r → F)
  task := packetContext q
  x := q.x
  y := q.y
  size := congrArg (finrank (ZMod p) F * ·) (Stack.dimension (Pi.basisFun F (Fin q.n)) q.r)
  restore := id

def packetBases {e : ℕ} (b : Basis (Fin e) (ZMod p) F) :
    Passive.JobBases (packetJob q p) :=
  ⟨e,q.r*q.r,q.r*q.n,b,Stack.matrices F q.r,Stack.rowBasis (Pi.basisFun F (Fin q.n)) q.r⟩

theorem packet_scalar :
    Passive.scalarFibre (packetJob q p).task (f.comp (packetJob q p).incl).rangeRestrict := by
  intro g hg
  change ↥q.H at g
  have h : g ∈ (f.comp q.H.subtype).ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  obtain ⟨c,hc⟩ := q.scalar g h
  obtain ⟨a,ha⟩ := Ordinary.lift_scale q.ρ
  refine ⟨a*c,fun (x : Stack.Rows F (Fin q.n → F) q.r) => LinearMap.ext fun v => ?_⟩
  change Ordinary.lift q.ρ g (x v) = (↑(a*c) : F) • x v
  rw [ha,hc,Units.val_mul,mul_smul]

end Cut

end Mixed
end GI.LogSquared.Positions
end

