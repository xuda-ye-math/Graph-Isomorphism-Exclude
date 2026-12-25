module

public import GIMachine.First.Quartic.Radical.Prepare
public import GIMachine.First.Image.Extract
public import GIMachine.First.Cap.Fields

@[expose] public section

/-!
# Reading an adjusted packet at the request scale

The header records the scale, the degree and the size of the original
problem. The row image is recomputed from the adjusted packet. Neither
an image list nor a first factor is an input to the routine.
-/

noncomputable section

namespace GI.RAM.First.Quartic

open Formula GI.Tables GI.Tables.Fixed

structure Request where
  d : ℕ
  hd : 5 ≤ d
  x : ImageTask d 10
  original : Bits
  table : Packet
  measure : x.N = 16 + original.length
  image : Image.code table = Codec.nat.put x.b ++ Affine.node (Node.top x)

namespace Request

variable (y : Request)

def body := Codec.nat.put y.d ++ (Codec.nat.put y.x.N ++ y.table.encode)

def start := Codec.nat.put (y.d ^ 2) ++ y.body

def input := Codec.nat.put (GI.Quartic.requestScale y.d) ++ y.body

def ports := Restrict.single input

theorem header : Word ports body :=
  ((Restrict.input input).afterFields (Num.const _ 1)).congr
    (fun _ => Restrict.after_one _ _)

theorem scale : Num ports (fun i => GI.Quartic.requestScale i.d) :=
  (Restrict.input input).headField.congr (fun _ => field_zero _ _)

theorem degree : Num ports d := header.headField.congr (fun _ => field_zero _ _)

theorem oldScale : Num ports (fun i => (Scales.mk i.d).P) := by
  apply (Cap.capped scale (Cap.square degree)).congr
  intro i
  exact min_eq_right (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.clog_le_of_le_pow (GI.Quartic.degree_pow i.hd)) 2))

theorem size : Num ports (fun i => i.x.N) :=
  (header.field (Num.const _ 1)).congr (fun _ => by rw [body,field_succ,field_zero])

theorem packet : Word ports (fun i => i.table.encode) :=
  (header.afterFields (Num.const _ 2)).congr (fun _ => by
    rw [body,Restrict.after_succ,Restrict.after_one])

theorem visible : Word ports (fun i => Codec.nat.put i.x.b ++ Affine.node (Node.top i.x)) := by
  have b := Restrict.rows_num packet
  exact (b.put.append (Image.compressed_word b (Image.rows_word packet))).congr image

theorem data : Affine.Data ports x where
  size := visible.headField.congr (fun _ => field_zero _ _)
  bound := (Cap.fixed_power oldScale 14).mul (Cap.fixed_power size 14)
  ambient := (visible.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  degree := degree
  measure := size
  scale := oldScale

variable (r : Rates)

def output := Codec.nat.put (GI.Quartic.requestScale y.d) ++
  (Codec.nat.put y.d ++ (Codec.nat.put y.x.N ++
    (description (Fixed.Quartic.prepare r y.x) ++ y.table.encode)))

theorem output_word : Word ports (fun i => i.output r) :=
  scale.put.append (degree.put.append (size.put.append
    ((prepared_word r x hd data scale).append packet)))

def build : Level.Routine input (fun i => i.output r) :=
  Level.compile (output_word r)

end Request
end GI.RAM.First.Quartic
