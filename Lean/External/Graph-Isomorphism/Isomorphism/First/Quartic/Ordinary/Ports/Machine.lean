module

public import Isomorphism.First.Quartic.Ordinary.Ports.State

@[expose] public section

/-!
# Charging a fixed program for the ordinary replay ports

The polynomial depends only on startup and the formula. The
caller may use any charge covering the scale, without passing
that charge to the machine.
-/

namespace GI.Quartic.Large.Linear.Engine.Adapter

open GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion

theorem price (A b C e d m n : ℕ) {r fee : ℕ} (h : r ≤ fee) :
    1+A*(2+d+r)^b+(1+C*(1+d+fee+m+n+1)^e+(1+(2*r+1)+(2*n+1))) ≤
      (10+A+C)*(2+d+fee+m+n)^(1+b+e) := by
  let w := 2+d+fee+m+n
  have hw : 0 < w := by unfold w; omega
  have a := First.Cap.scale (A := A) (show 2+d+r ≤ w by unfold w; omega) hw
    (by omega : b ≤ 1+b+e)
  have c := First.Cap.scale (A := C) (show 1+d+fee+m+n+1 ≤ w by unfold w; omega) hw
    (by omega : e ≤ 1+b+e)
  have t : w ≤ w^(1+b+e) := Nat.le_self_pow (by omega) _
  rw [Nat.add_mul,Nat.add_mul]
  unfold w at *
  omega

variable {α : Type} (x : α → Sample) (v y out : α → Bits)

structure Machine (k : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (j : α) (fee : ℕ), (x j).scale ≤ fee →
    ∀ s : State, Ports (6+k) s → s.reg 26 = Codec.nat.put (x j).d →
    RunsTo code ((s.set 0 (v j)).set 1 (y j)) (s.set 0 (out j))
      (A*(2+(x j).d+fee+(v j).length+(y j).length)^b)

theorem compile (k : ℕ) (h : Word (context x v y) out) :
    Nonempty (Machine x v y out k) := by
  obtain ⟨p,_,⟨C,e,hC⟩,run⟩ := h.assign port (base := 32+k) (dst := 0)
    (by intro i; unfold port; split <;> omega) (by omega)
  let f := Startup.block k
  refine ⟨⟨.seq f.code (.seq p (.seq (clear 2) (clear 1))),
    10+f.A+C,1+f.b+e,?_⟩⟩
  intro j fee hfee s hs hd
  have beginRun := f.run (x j).d (x j).hd s hs hd (v j) (y j)
  have bound := size x v y j fee hfee
  have step := run (ready x v y j s) j _ (inputs x v y j hd) bound
    (by change (v j).length ≤ _; exact bound 0) (free x v y j hs)
  have done := release x v y j hs (out j)
  exact (beginRun.seq ((step.mono (hC _)).seq done)).mono (price _ _ _ _ _ _ _ hfee)

noncomputable def machine (k : ℕ) (h : Word (context x v y) out) :
    Machine x v y out k := Classical.choice (compile x v y out k h)

end GI.Quartic.Large.Linear.Engine.Adapter
