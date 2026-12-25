module

public import GIReduce.Vector.Affine.Principal.LayerSearch

@[expose] public section

/-!
# Chief series with short generators and scalar layer centers

All indices refer to the same ambient group. The endpoints are included even
for the trivial group. Each perfect section has an explicit lift of a simple
seed in the relevant quotient.
-/

namespace GI.Vector.Affine.Frame

open GI.Service GI.ChiefStep

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

structure ChiefLink (N : Frame.{0,0} p P d) (B U : N.NormalNode) where
  chief : ChiefStep B.group U.group
  kind : IsMulCommutative (sectionGroup B.group U.group) ∨
    Group.IsPerfect (sectionGroup B.group U.group) ∧ ChiefStep B.group U.group
  seed : N.G
  witness : Group.IsPerfect (sectionGroup B.group U.group) →
    seed ∈ U.group ∧ SimpleAt (QuotientGroup.mk' B.group seed)

structure Chief (N : Frame.{0,0} p P d) where
  simple : N.action.Simple
  positive : 0 < N.dimension
  n : ℕ
  level : Fin (n+1) → N.NormalNode
  first : (level 0).group = ⊥
  last : (level (Fin.last n)).group = ⊤
  link : ∀ i : Fin n, N.ChiefLink (level i.castSucc) (level i.succ)
  center : ∀ i, N.action.layerCenter (level i).group = N.action.intertwiners ⊤

namespace Chief

variable (C : N.Chief)

abbrev lower (i : Fin C.n) := C.level i.castSucc
abbrev upper (i : Fin C.n) := C.level i.succ

theorem step (i : Fin C.n) : ChiefStep (C.lower i).group (C.upper i).group :=
  (C.link i).chief

theorem kind (i : Fin C.n) :
    IsMulCommutative (sectionGroup (C.lower i).group (C.upper i).group) ∨
    Group.IsPerfect (sectionGroup (C.lower i).group (C.upper i).group) ∧
      ChiefStep (C.lower i).group (C.upper i).group :=
  (C.link i).kind

def seed (i : Fin C.n) : N.G := (C.link i).seed

theorem witness (i : Fin C.n)
    (hp : Group.IsPerfect (sectionGroup (C.lower i).group (C.upper i).group)) :
    C.seed i ∈ (C.upper i).group ∧ SimpleAt (QuotientGroup.mk' (C.lower i).group (C.seed i)) :=
  (C.link i).witness hp

theorem strictMono : StrictMono (fun i => (C.level i).group) :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (C.step i).strict

theorem mono : Monotone (fun i => (C.level i).group) := C.strictMono.monotone

theorem ordered {i j : Fin C.n} (h : i < j) : (C.upper i).group ≤ (C.lower j).group :=
  C.mono (show i.succ ≤ j.castSucc from h)

theorem minimal (i : Fin C.n) :
    let _ := section_normal (B := (C.lower i).group) (U := (C.upper i).group)
    MinimalNormal (sectionGroup (C.lower i).group (C.upper i).group) :=
  (C.step i).section_minimal

end Chief

end GI.Vector.Affine.Frame
