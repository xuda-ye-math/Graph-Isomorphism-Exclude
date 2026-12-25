module

public import Isomorphism.First.Quartic.Ordinary.Ports.Machine

@[expose] public section

/-!
# Contexts used by the three ordinary programs

The probe and the quotient computation have an empty reply port.
A positive return gets one certified reply. Its cost includes the
same scale reserve as the quotient test, irrespective of the visit
count of the return walk.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Adapter

open GI.Faithful GI.Faithful.Ordinary GI.RAM GI.RAM.Formula GI.RAM.FrameTable.Promotion

theorem Machine.single {α : Type} {x : α → Sample} {v out : α → Bits} {k : ℕ}
    (m : Machine x v (fun _ => []) out k) (i : α) (fee : ℕ) (h : (x i).scale ≤ fee)
    (s : State) (hs : Ports (6+k) s) (hd : s.reg 26 = Codec.nat.put (x i).d) :
    RunsTo m.code (s.set 0 (v i)) (s.set 0 (out i))
      (m.A*(2+(x i).d+fee+(v i).length)^m.b) := by
  have r := m.run i fee h s hs hd
  rwa [State.set_eq _ (show (s.set 0 (v i)).reg 1 = [] from hs.1 1 (by decide))] at r

structure FrameInput where
  x : Sample
  F : Frame x.j
  he : Entry F

abbrev Return := Σ i : FrameInput,
  {r : (i.F.question i.x.hd).pureTop.Reply // (i.F.question i.x.hd).pureTop.Good r}

def initial (x : Sample) := x.j.payload.encode

def query (i : FrameInput) := shortWord i.F

def incoming (i : Return) := (i.1.F.question i.1.x.hd).pureTop.wireReply i.2.val

theorem process_le (i : Return) (e : ℕ) :
    i.1.x.scale ≤ (i.1.F.process i.1.x.hd e i.2.val).2 :=
  (Startup.actual_le i.1.x e i.1.F (i.1.x.t.fromTop (i.1.F.route i.1.x.hd)
    ((i.1.F.question i.1.x.hd).read i.2.val)).visits).trans (Nat.le_add_right _ _)

def probe (p : Primitives) (k e : ℕ) :=
  machine id initial (fun _ => []) (fun x => Linear.attempt x.j x.hd e) (k+2)
    (p.attempt e (given id initial (fun _ => []) (source id initial _)))

def candidate (p : Primitives) (k : ℕ) :=
  machine FrameInput.x query (fun _ => []) (fun i => Size.packet i.F i.x.hd) (k+1)
    (p.quotient (F := FrameInput.F) (framed FrameInput.x (fun _ => []) FrameInput.F)
      FrameInput.he (source FrameInput.x query _))

def process (p : Primitives) (k e : ℕ) :=
  let x := fun i : Return => i.1.x
  let F := fun i : Return => i.1.F
  let v := fun i => shortWord (F i)
  machine x v incoming (fun i => (x i).j.encodeReply ((F i).process (x i).hd e i.2.val).1) k
    (p.positive e (F := F) (framed x incoming F)
      (fun i => i.1.he) (source x v incoming) (fun i => i.2.val)
      (reply x v incoming) (fun i => i.2.property))

end GI.Quartic.Large.Linear.Engine.Adapter
