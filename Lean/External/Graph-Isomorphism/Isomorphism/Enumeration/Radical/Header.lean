module

public import Isomorphism.Enumeration.Radical.Compute
public import GIMachine.First.Image.Extract
public import GIMachine.First.Cap.Fields
public import GIMachine.First.Cap.Program
public import Isomorphism.First.Caller.Image.Program
public import Isomorphism.First.Caller.Adjusted.Interface
public import Isomorphism.First.Caller.Kernel

@[expose] public section

/-!
# Reading an adjusted packet at the request scale

The header records the scale, the degree and the size of the original
problem. The row image is recomputed from the adjusted packet. Neither
an image list nor a first factor is an input to the routine.
-/

noncomputable section

namespace GI.RAM.First.Enumeration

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

def start := Codec.nat.put (GI.Enumeration.degreeExponent y.d) ++ y.body

def input := Codec.nat.put (GI.Enumeration.workScale y.d) ++ y.body

def ports := Restrict.single input

theorem header : Word ports body :=
  ((Restrict.input input).afterFields (Num.const _ 1)).congr
    (fun _ => Restrict.after_one _ _)

theorem scale : Num ports (fun i => GI.Enumeration.workScale i.d) :=
  (Restrict.input input).headField.congr (fun _ => field_zero _ _)

theorem degree : Num ports d := header.headField.congr (fun _ => field_zero _ _)

theorem oldScale : Num ports (fun i => (Scales.mk i.d).P) := by
  apply (Cap.capped scale (Cap.square degree)).congr
  intro i
  exact min_eq_right (GI.Enumeration.request_le_work i.hd)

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

def output := Codec.nat.put (GI.Enumeration.workScale y.d) ++
  (Codec.nat.put y.d ++ (Codec.nat.put y.x.N ++
    (description (Fixed.Enumeration.prepare r y.x) ++ y.table.encode)))

theorem output_word : Word ports (fun i => i.output r) :=
  scale.put.append (degree.put.append (size.put.append
    ((prepared_word r x hd data scale).append packet)))

def build : Level.Routine input (fun i => i.output r) :=
  Level.compile (output_word r)

end Request
end GI.RAM.First.Enumeration

end

/-!
# The front of the table preparation program

Read the adjusted packet from register zero and leave both the original
packet and the degree intact. The power loop takes the product of the degree with
the ceiling logarithm of the degree plus two.
-/

noncomputable section

namespace GI.RAM.First.Enumeration.Request

open Formula

def incoming (y : Request) := y.table.encode

def fields : Context Request := ⟨Option Bool, fun i p => match i with
  | none => p.incoming
  | some false => Codec.nat.put p.d
  | some true => p.original⟩

def loc (deg : ℕ) : Option Bool → ℕ
  | none => 0
  | some false => 26
  | some true => 30+deg

theorem start_word : Word fields start := by
  have hd : Num fields d := (Word.input fields (some false)).headField.congr
    (fun p => by simpa [fields] using field_zero p.d [])
  have hn : Num fields (fun p => p.x.N) :=
    ((Num.const fields 16).add (Word.input fields (some true)).length).congr
      (fun p => p.measure.symm)
  exact (hd.mul (Cap.log_num (hd.add (Num.const _ 2)))).put.append
    (hd.put.append (hn.put.append (Word.input fields none)))

theorem input_length (y : Request) :
    y.input.length = GI.Enumeration.workScale y.d + y.original.length +
      y.d + y.table.encode.length + 19 := by
  simp only [input,body,List.length_append,Codec.nat_length,measure]
  omega

structure Front (deg : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ (p : Request) (s : State), high (deg+13) s →
    s.reg 26 = Codec.nat.put p.d → s.reg (30+deg) = p.original → s.reg 0 = p.table.encode →
    RunsTo code s (s.set 0 p.start) (A * (p.input.length+1)^b)

def front (deg : ℕ) : Front deg := Classical.choice (by
  have hl : ∀ i, loc deg i < 30+(deg+13) := by
    rintro (_ | (_ | _)) <;> simp only [loc] <;> omega
  obtain ⟨P,_,⟨A,b,price⟩,run⟩ := start_word.assign (loc deg) hl
    (show 0 < 30+(deg+13) by omega)
  refine ⟨P,A,b,?_⟩
  intro p s hh hd ht hw
  have len := input_length p
  refine (run s p p.input.length ?_ ?_ ?_ hh).mono (price _)
  · rintro (_ | (_ | _))
    · exact hw
    · exact hd
    · exact ht
  · rintro (_ | (_ | _)) <;> simp only [fields,incoming,Codec.nat_length] <;> omega
  · rw [hw]
    omega)

end GI.RAM.First.Enumeration.Request

end

/-!
# Launching the uniform preparation program

One finite program computes the scale and prepares the full radical,
including a possibly empty chain. Every register except zero is restored.
The polynomial uses the lengths of the two packets, the degree and the
request scale. No first-factor oracle is required.
-/

noncomputable section

namespace GI.RAM.First.Enumeration.Launch

open GI.Tables GI.RAM.First.Enumeration.Request

variable (deg : ℕ) (r : Rates)

def program := Program.seq (front deg).code
  (.seq Cap.power ((Request.build r).code (deg+13)))

def factor := 34 + (front deg).A + (Request.build r).A

def exponent := max 2 (max (front deg).b (Request.build r).b)

def coefficient := factor deg r * 10 ^ exponent deg r

def width (y : Request) :=
  GI.Enumeration.workScale y.d + y.original.length + y.d + y.table.encode.length + 2

theorem launch (y : Request) (s : State) (hh : high (deg+13) s)
    (hd : s.reg 26 = Codec.nat.put y.d) (ht : s.reg (30+deg) = y.original)
    (hw : s.reg 0 = y.table.encode) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) :
    RunsTo (program deg r) s (s.set 0 (y.output r))
      (factor deg r * (y.input.length+1)^exponent deg r) := by
  have hv : 0 < y.input.length+1 := Nat.succ_pos _
  have initial := ((front deg).run y s hh hd ht hw).mono
    (Cap.scale (le_refl _) hv (show (front deg).b ≤ exponent deg r by unfold exponent; omega))
  have he : 2 ^ (GI.Enumeration.degreeExponent y.d) + 1 ≤ y.input.length + 1 := by
    rw [input_length,GI.Enumeration.workScale]
    omega
  have power := (Cap.power_run (GI.Enumeration.degreeExponent y.d) y.body _ (State.set_here s 0 y.start)
    h₂ h₃ h₄).mono (Cap.scale he hv (show 2 ≤ exponent deg r from le_max_left _ _))
  rw [State.set_set] at power
  have ready : high (deg+13) (s.set 0 y.input) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hh i hi
  have finish := ((Request.build r).run (deg+13) y _ ready (State.set_here ..)).mono
    (Cap.scale (le_refl _) hv (show (Request.build r).b ≤ exponent deg r by unfold exponent; omega))
  rw [State.set_set] at finish
  refine (initial.seq (power.seq finish)).mono ?_
  have hp : 0 < (y.input.length+1)^exponent deg r := Nat.pow_pos hv
  simp only [factor,Nat.add_mul]
  omega

theorem run (y : Request) (s : State) (hh : high (deg+13) s)
    (hd : s.reg 26 = Codec.nat.put y.d) (ht : s.reg (30+deg) = y.original)
    (hw : s.reg 0 = y.table.encode) (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₄ : s.reg 4 = []) :
    RunsTo (program deg r) s (s.set 0 (y.output r))
      (coefficient deg r * (width y)^exponent deg r) := by
  refine (launch deg r y s hh hd ht hw h₂ h₃ h₄).mono ?_
  rw [coefficient,Nat.mul_assoc,← Nat.mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [input_length,width]
  omega

end GI.RAM.First.Enumeration.Launch

end

/-!
# The adjusted primitive packet on the caller registers

Register zero holds the adjusted table throughout the interface.
The header is derived from the degree register and the original packet.
No proof of a first factor and no auxiliary action are inputs.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Enumeration

open GI.RAM GI.Tables GI.RAM.First.Enumeration
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (hd : 5 ≤ d) (x : Tables.Residual R t 10)

def request : First.Enumeration.Request where
  d := d
  hd := hd
  x := (Fixed.task x).image
  original := (t.packet R).encode
  table := packet x.scope.base x.action x.restricted
  measure := rfl
  image := image_eq (Fixed.task x) x.restricted

def reserve :=
  GI.Enumeration.workScale d + (t.packet R).encode.length + d + (adjustOutput x).length + 2

def prepared (r : Rates) :=
  Codec.nat.put (GI.Enumeration.workScale d) ++
    (Codec.nat.put d ++ (Codec.nat.put (t.measure R) ++
      (description (Fixed.Enumeration.prepare r (Fixed.task x).image) ++ adjustOutput x)))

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

end GI.Graph.FirstPlans.Frame.Layers.Enumeration

end
