module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Join
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Dispatch.Scalar

@[expose] public section

/-!
# Stack commands for the solvable subspace recursion

A split keeps the two headers separate. The lower endpoint is computed
first. Its success determines the subgroup for the upper endpoint,
whose return needs the original rows, cut and lower representative.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow

open Solvable
open Solvable.Control (tag done narrowHeader accepts prepend short result gather)

def main (X : Job) := tag 1 X.packet

def abelian (X : Job) := tag 2 X.packet

def narrow (X : Job) (k : ℕ) (B : X.N.Family k) := narrowHeader X.toFrame k B ++ X.packet

def scalar (X : Job) := tag 4 X.packet

def divide (X : Job) (C : X.N.Cut) (j : ℕ) (header : Bits) :=
  Driver.frame header ++ (Codec.nat.put j ++ (Driver.frame X.packet ++ X.rows C.rows))

def split (X : Job) (C : X.N.Cut) (j : ℕ) (header : Bits) := tag 5 (divide X C j header)

def restore (X : Job) (C : X.N.Cut) (w : X.N.G) (high : Bits) :=
  Driver.frame high ++ (Driver.frame X.packet ++
    (Driver.frame (X.rows C.rows) ++ (Codec.permutation X.n).put (X.act w)))

def join (X : Job) (C : X.N.Cut) (w : X.N.G) (high : Bits) := tag 6 (restore X C w high)

def batch (X : Job) (s ws : List X.N.G) (header : Bits)
    (z : X.N.G → Option (GeneratorCoset (listGroup s))) (i : ℕ) :=
  Driver.frame X.packet ++ (Driver.frame (X.groupWord s) ++ (Driver.frame (X.groupWord ws) ++
    (Driver.frame header ++ (Codec.nat.put i ++ Branch.batch X.toFrame s (ws.take i) z))))

def scan (X : Job) (s ws : List X.N.G) (header : Bits)
    (z : X.N.G → Option (GeneratorCoset (listGroup s))) (i : ℕ) :=
  tag 7 (batch X s ws header z i)


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LinearRAM.Flow
