module

public import Isomorphism.Quartic.Affine.Descent.Routine
public import GIMachine.First.Meet.Formatter
public import GIReduce.Vector.Affine.Assembly.Pull

@[expose] public section

/-!
# A single short-domain constraint on an arbitrary affine cover

The two generator lists are aligned by position. The caller may
supply any permitted short-domain bound, independently of the
dimension or of the number of points of the covering group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open GI.Faithful GI.Vector.Affine GI.Quartic.Inflation

structure Pull (b : ℕ) where
  d : ℕ
  N : ℕ
  hd : 5 ≤ d
  hN : 16 ≤ N
  p : ℕ
  [prime : Fact p.Prime]
  P : Type
  [finite : Fintype P]
  [equal : DecidableEq P]
  M : GI.Vector.Affine.Frame.{0,0,0} p P d
  m : ℕ
  u : M.G →* Perm m
  view : Descent.View M u
  n : ℕ
  f : M.G →* Perm n
  allowed : Option (GeneratorCoset (Perm n))
  hn : n ≤ (Scales.mk (d + Nat.clog 2 N)).P ^ b

attribute [instance] Pull.prime Pull.finite Pull.equal

namespace Pull

variable {b : ℕ} (z : Pull b)

def input :=
  Codec.nat.put z.m ++ (Codec.nat.put z.n ++
    (Driver.frame ((Codec.permutation z.m).list.put (z.M.gens.map z.u)) ++
      (Driver.frame ((Codec.permutation z.n).list.put (z.M.gens.map z.f)) ++
        Meet.tag z.allowed)))

def output (E : Short.Engine) := Solvable.reply z.u (z.M.solve z.f E z.allowed).1

end Pull

def Pulls (i b : ℕ) (E : Short.Engine) :=
  Descent.Routine (fun z : Pull b => z.d) (fun z => capacity z.d i z.N)
    Pull.input (fun z => z.output E)

end GI.RAM.First.Quartic.Inflation.Affine.Induced
