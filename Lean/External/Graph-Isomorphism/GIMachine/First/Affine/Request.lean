module

public import GIMachine.First.Affine.Prepare
public import GIMachine.First.Affine.Refine.Packet
public import GIMachine.First.Cap.Fields

@[expose] public section

/-!
# A preparation request with the exact expanded scale

The incoming word retains the degree bound and the original measure.
Its payload is the ordered image list and a suffix which will become
the first table of the subsequent traversal.
-/

noncomputable section

namespace GI.RAM.First.Affine

open GI.Tables GI.Tables.Fixed Formula

structure Request where
  d : ℕ
  hd : 5 ≤ d
  x : ImageTask d 10
  F : Tables.Fixed.First x
  ha : IsMulCommutative F.U
  suffix : Bits

namespace Request

variable (y : Request)

def body :=
  Codec.nat.put y.d ++ (Codec.nat.put y.x.N ++ (Codec.nat.put y.x.b ++
    (node (Node.top y.x) ++ y.suffix)))

def start := Codec.nat.put ((Scales.mk y.d).r ^ 2) ++ y.body

def input := Codec.nat.put (Scales.mk y.d).P ++ y.body

def ports := Restrict.single input

theorem header : Word ports body :=
  ((Restrict.input input).afterFields (Num.const _ 1)).congr
    (fun _ => Restrict.after_one _ _)

theorem scale : Num ports (fun i => (Scales.mk i.d).P) :=
  (Restrict.input input).headField.congr (fun _ => field_zero _ _)

theorem degree : Num ports d := header.headField.congr (fun _ => field_zero _ _)

theorem measure : Num ports (fun i => i.x.N) :=
  (header.field (Num.const _ 1)).congr (fun _ => by rw [body,field_succ,field_zero])

theorem size : Num ports (fun i => i.x.b) :=
  (header.field (Num.const _ 2)).congr (fun _ => by
    rw [body,field_succ,field_succ,field_zero])

theorem payload : Word ports (fun i => node (Node.top i.x) ++ i.suffix) :=
  (header.afterFields (Num.const _ 3)).congr (fun _ => by
    rw [body,Restrict.after_succ,Restrict.after_succ,Restrict.after_one])

theorem columns : Image.Given ports x (fun i => Node.top i.x) ∧ Word ports suffix :=
  Refine.split_node (x := x) (U := fun i => Node.top i.x) size payload

theorem data : Data ports x where
  size := size
  bound := (Cap.fixed_power scale 14).mul (Cap.fixed_power measure 14)
  ambient := columns.1
  degree := degree
  measure := measure
  scale := scale

variable {a : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

def output := description (prepared r aut y.hd y.x y.F y.ha) ++ y.suffix

def build (R : RadicalComputer r aut) (L : RefinementComputer) :
    Level.Routine input (fun i => i.output r aut) :=
  Level.compile ((prepared_word x r aut hd F ha R L data).append columns.2)

end Request
end GI.RAM.First.Affine

