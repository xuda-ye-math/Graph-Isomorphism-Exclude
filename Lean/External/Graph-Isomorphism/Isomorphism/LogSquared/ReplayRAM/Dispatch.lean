module

public import Isomorphism.LogSquared.ReplayRAM.Choice

@[expose] public section

/-! # Compile the two local arms and pay for reading their control bit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace ProgramPath

variable {A : Source} {k : ℕ} {B : ProgramPath A}

namespace Tools

variable (T : Tools B k)

def charge (a b : ℕ) (v : Visit) :=
  1 + a*(v.d+1+(T.limit v+1)+1)^b + (3+T.cost v)

theorem priced (a b : ℕ) : Paid Visit.size Visit.d (T.charge a b) := by
  let c := Paid.const Visit.size Visit.d
  have d : Paid Visit.size Visit.d Visit.d :=
    (Paid.scale _ _).mono fun v => (Nat.le_add_right _ 2).trans (Scales.mk v.d).degree_le_P
  have len := (((d.add (c 1)).add (T.limit_paid.add (c 1))).add (c 1)).pow b
  exact ((c 1).add ((c a).mul len)).add ((c 3).add T.cost_paid)

include T in
theorem install {p : Program} (leaf : LogSquaredWindow.Implements (k+2+64) A.base p) :
    Nonempty (B.route.Local k) := by
  obtain ⟨code,a,b,exec⟩ := Switch.switch (k+2) T.p (short (k+2) p)
  refine ⟨code,T.charge a b,fun v => T.limit v+1,
    T.priced a b,T.limit_paid.add (Paid.const _ _ 1),?_,?_⟩
  · intro v q r h
    obtain ⟨_,_,rfl,small,_⟩ := T.choose leaf v q r h
    exact Nat.succ_le_succ small
  intro v q r h
  obtain ⟨tag,u,rfl,small,run⟩ := T.choose leaf v q r h
  intro s hs hc
  have l : (Switch.Port.mk v.d tag u).wire.length ≤ v.d+1+(T.limit v+1) := by
    simp only [Switch.Port.wire,header,List.length_append,Codec.nat_length,List.length_cons]
    omega
  exact (exec ⟨v.d,tag,u⟩ r (T.cost v) run s hs hc).mono
    (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ l) _)) _) _)

end Tools
end ProgramPath

end GI.LogSquared.Replay
end
