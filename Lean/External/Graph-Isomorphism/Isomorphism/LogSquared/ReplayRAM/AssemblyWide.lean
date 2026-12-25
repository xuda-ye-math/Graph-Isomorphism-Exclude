module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyBase

@[expose] public section

/-! # Instantiate the interface with the terminal cut and the whole-frame solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

def standard (F : Family c w) (P : Projections c w) (e : ℕ)
    (D : Direct (cutoff (params c w e).domains)) {i j : ℕ}
    (price : ∀ d hd, (P.use d hd).Priced i j) : Assembly c w e where
  family := F
  proj := P
  leaf := D
  T d hd := passes (F.use d hd) hd e (P.use d hd) (P.correct d hd)
  whole_eq _ _ _ := rfl
  valid d hd := Wide.correct _ hd _ _ _ (F.correct d hd)
  a := Exact.cutA c F.a F.b e
  b := Exact.cutB c F.b F.m e
  r := 2*F.m
  u := 2*F.u
  l := Exact.wholeA c F.a F.m (i*(w+1+2)^2) j e
  m := Exact.wholeB c F.b F.m j e
  n := F.m
  cost d hd := Wide.priced _ hd _ _ _ (F.price d hd) (price d hd)
end Assembly

end GI.LogSquared.Replay
end
