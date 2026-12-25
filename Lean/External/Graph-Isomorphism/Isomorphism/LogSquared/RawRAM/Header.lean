module

public import Isomorphism.LogSquared.LocalRAM.Ports
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Stream
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Two
public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Interface

@[expose] public section

/-! # Affine headers without an exponential unary register -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

scoped instance compact : HeaderScale (fun _ => 0) := ⟨fun _ => 0⟩

variable {α : Type} {Γ : Formula.Context α}

variable (v : Site)

def caller (extra : Bits) : Bits :=
  Codec.nat.put v.x.m ++ (Codec.nat.put v.x.F.degree ++ pair (GI.Quartic.OrdinaryRAM.packet v.x.F)
    (pair ((Codec.permutation _).list.put (v.x.j.cover.generators.map v.x.F.top))
      (pair v.B.generatorBits (pair v.U.generatorBits
        (pair ((v.x.j.single v.x.hd).pairBits v.e.pair) (pair (wire v.e.frame v.e.job) extra))))))

def start (extra t : Bits) : Request where
  d := v.x.d
  hd := v.x.hd
  s := (v.x.j.single v.x.hd).measure
  p := v.B.characteristic v.U
  prime := ⟨v.vector.prime⟩
  P := Layer.Pair (v.x.j.single v.x.hd).points
  M := v.e.frame
  x := v.e.job
  h := v.e.size
  ordered := (v.x.j.single v.x.hd).pairDomain.nodup
  caller := caller v extra
  tape := t

def fields (extra : Bits) := header v.x.d (v.x.j.single v.x.hd).measure (caller v extra)

theorem fields_eq (extra : Bits) :
    fields v extra = Codec.nat.put v.x.d ++ (Codec.nat.put (v.x.j.single v.x.hd).measure ++
      (Codec.nat.put 0 ++ caller v extra)) := rfl

end GI.LogSquared.Feedback.RawPlay
end
