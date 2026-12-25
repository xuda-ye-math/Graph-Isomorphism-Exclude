module

public import Isomorphism.LogSquared.LightRAM.Limits
public import GIReduce.Algebra.Finite.ExtensionRows.Tower
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Packet

@[expose] public section

/-! # Physical coordinates in both the current basis and the original basis -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.RAM.Quartic GI.Faithful GI.FiniteAlgebra
open Mixed.Replay (wrap receipts)

namespace Job

variable (t : Job)

abbrev amb := EqualizerRAM.ambient t.N.R t.B.v

abbrev probes (n : ℕ) := (Coordinates.fromBasis
  (ExtensionRows.tower t.B.e (Pi.basisFun t.B.F (Fin n)))).tests

abbrev vector (u : t.N.V) := Elimination.row (t.probes t.N.n) (t.N.b.equivFun u)

abbrev coefficient (j : Fin t.N.m) (k : Fin t.N.n) :=
  MulOpposite.op (t.N.a j) • t.N.b k

def columns (j : Fin t.N.m) :=
  Elimination.rows (t.probes t.N.n) (List.ofFn fun i => t.N.b.equivFun (t.coefficient j i))

def coefficients := receipts ((List.ofFn t.columns).map id)

def images := Elimination.rows (t.probes t.dim) (List.ofFn fun i => t.frame (t.N.b i))

local infixr:64 " ◇ " => Mail.pair

def header : Bits :=
  Codec.nat.put t.B.p ◇ Codec.nat.put t.N.n ◇ Codec.nat.put t.N.m ◇
    Codec.nat.put t.N.degree ◇ Codec.nat.put t.B.b

def groups : Bits :=
  (Codec.permutation t.width).list.put (t.N.R.actual.map t.act) ◇
    (Codec.permutation t.width).list.put (t.N.R.ambient.map t.amb) ◇
    EqualizerRAM.anchors t.N.R t.B.v ◇
    (Mixed.Cover.board t.x).code (Mixed.Cover.letters t.x) ◇
    receipts ((Mixed.Cover.fibers t.x).map id)

def vectors := t.vector t.N.x ◇ t.vector t.N.y ◇ t.coefficients ◇ t.images

def packet := t.header ◇ t.groups ◇ t.vectors

end Job

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
