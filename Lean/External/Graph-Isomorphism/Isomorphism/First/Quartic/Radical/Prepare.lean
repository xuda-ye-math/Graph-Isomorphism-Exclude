module

public import GIMachine.First.Quartic.Radical.Launch
public import Isomorphism.First.Caller.Image.Program
public import Isomorphism.First.Caller.Adjusted.Interface
public import Isomorphism.First.Caller.Kernel

@[expose] public section

/-!
# The adjusted primitive packet on the caller registers

Register zero holds the adjusted table throughout the interface.
The header is derived from the degree register and the original packet.
No proof of a first factor and no auxiliary action are inputs.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Quartic

open GI.RAM GI.Tables GI.RAM.First.Quartic
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (hd : 5 ≤ d) (x : Tables.Residual R t 10)

def request : First.Quartic.Request where
  d := d
  hd := hd
  x := (Fixed.task x).image
  original := (t.packet R).encode
  table := packet x.scope.base x.action x.restricted
  measure := rfl
  image := image_eq (Fixed.task x) x.restricted

def reserve :=
  GI.Quartic.requestScale d + (t.packet R).encode.length + d + (adjustOutput x).length + 2

def prepared (r : Rates) :=
  Codec.nat.put (GI.Quartic.requestScale d) ++
    (Codec.nat.put d ++ (Codec.nat.put (t.measure R) ++
      (description (Fixed.Quartic.prepare r (Fixed.task x).image) ++ adjustOutput x)))

variable (deg : ℕ) (r : Rates)

include hd in
theorem prepare_run (s : State) (hs : (localPort (deg+13)).prepared d s)
    (ht : s.reg (30+deg) = (t.packet R).encode) (hw : s.reg 0 = adjustOutput x) :
    RunsTo (Launch.program deg r) s (s.set 0 (prepared x r))
      (Launch.coefficient deg r * (reserve x)^Launch.exponent deg r) :=
  Launch.run deg r (request hd x) s (fun i hi => hs.1 i (.inr hi)) hs.2 ht hw
    (hs.1 2 (.inl (by decide))) (hs.1 3 (.inl (by decide))) (hs.1 4 (.inl (by decide)))

include hd in
theorem prepare_set (s : State) (hs : (localPort (deg+13)).prepared d s)
    (ht : s.reg (30+deg) = (t.packet R).encode) :
    RunsTo (Launch.program deg r) (s.set 0 (adjustOutput x)) (s.set 0 (prepared x r))
      (Launch.coefficient deg r * (reserve x)^Launch.exponent deg r) := by
  have hh : (localPort (deg+13)).prepared d (s.set 0 (adjustOutput x)) := by
    refine ⟨fun i hi => ?_,hs.2⟩
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i hi
  have step := prepare_run hd x deg r _ hh
    (by rw [State.set_other _ (show 30+deg ≠ 0 by omega)]; exact ht) (State.set_here ..)
  rwa [State.set_set] at step

end GI.Graph.FirstPlans.Frame.Layers.Quartic
