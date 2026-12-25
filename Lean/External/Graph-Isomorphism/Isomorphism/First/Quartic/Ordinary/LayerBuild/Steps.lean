module

public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Request
public import Isomorphism.First.Quartic.Ordinary.LayerBuild.Stack
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Select
public import GIMachine.Quartic.Affine.Change.Quotient
public import GIMachine.Quartic.Affine.Change.Residual

@[expose] public section

/-!
# Commands at an affine cut

The parent input is paired with the complete event returned by the
first child. A pending question passes back unchanged. A successful
upper answer supplies the ordered generators for the lower problem,
and the second return carries out the right shift.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.HeaderScale machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Faithful GI.Faithful.Inflated GI.Vector.Affine


variable {k : ℕ}

def flag (x y : Bits) := y.headD false :: pair x y.tail

structure Positive where
  r : Request
  pos : 0 < r.M.dimension

namespace Positive

variable (z : Positive)

def input := z.r.input

def pick := decision z.r.M (z.r.M.select z.pos)

def tag := flag z.input z.pick

theorem expose (tw : RAM.Quartic.Nonunit.Twist) : Transform input tag := by
  intro α Γ f h
  have hv := (Request.read (fun i => (f i).r) h).2.2.2.2.1
  exact bringForward (writePair h (hv.select tw (fun i => (f i).pos)))

end Positive

structure Upper where
  z : Positive
  C : z.r.M.Cut
  chosen : z.r.M.select z.pos = .inl C

namespace Upper

variable (u : Upper)

def code := rows u.z.r.M.coords u.C.rows

def input := pair u.z.r.input u.code

def task := enter u.z.r.head (wire u.C.upper (u.z.r.x.quotient u.C)) u.z.r.tape

def command := true :: u.task

theorem select (tw : RAM.Quartic.Nonunit.Twist) :
    Transform (fun u : Upper => u.z.r.input) code := by
  intro α Γ f h
  have hv := (Request.read (fun i => (f i).z.r) h).2.2.2.2.1
  have hd := hv.select tw (fun i => (f i).z.pos)
  apply (hd.drop (Num.const _ 1)).congr
  intro i
  rw [(f i).chosen]
  rfl

theorem execute : Transform input command := by
  intro α Γ f h
  obtain ⟨hx,hc⟩ := readPair h
  obtain ⟨_,_,_,hh,hv,ht⟩ := Request.read (fun i => (f i).z.r) hx
  have hq := Change.quotient hv (fun i => (f i).C) hc
  exact (Word.const Γ [true,false]).append (writePair hh (writePair hq ht))

end Upper

structure Residual where
  u : Upper
  b : GeneratorCoset u.z.r.M.G
  correct : b.solutions = (u.z.r.x.quotient u.C).solutions
  tape : Bits

namespace Residual

variable (r : Residual)

def answer := (Payload.cosetCodec (Fintype.card r.u.z.r.P)).put (r.b.project (cover r.u.z.r.M))

def input := pair r.u.z.r.input (pair r.answer r.tape)

theorem valid : (r.u.z.r.x.quotient r.u.C).Valid r.b :=
  ((r.u.z.r.x.quotient r.u.C).valid_iff r.b).mpr r.correct.le

def task := enter r.u.z.r.head (wire (r.u.C.lower.restrict r.b.generators)
  (r.u.z.r.x.checkedResidual r.u.C r.b r.valid)) r.tape

def command := true :: r.task

def saved := false :: pair r.u.z.r.input (returned (true::r.answer) r.tape)

theorem execute (tw : RAM.Quartic.Nonunit.Twist) (ev : Evaluates) : Transform input command := by
  intro α Γ f h
  obtain ⟨hx,hr⟩ := readPair h
  obtain ⟨hb,ht⟩ := readPair hr
  obtain ⟨_,_,_,hh,hv,_⟩ := Request.read (fun i => (f i).u.z.r) hx
  have hc := Upper.select tw (fun i => (f i).u) hx
  have hs := Change.residual_of ev hv (fun i => (f i).u.C) hc
    (fun i => (f i).u.z.r.M.numberedDomain.faithful)
    (fun i => (f i).b) (fun i => (f i).correct) hb
  exact (Word.const Γ [true,false]).append (writePair hh (writePair hs ht))

end Residual

structure Shift where
  r : Residual
  result : (r.u.C.lower.restrict r.b.generators).Clipped
  tail : Bits

namespace Shift

variable (w : Shift)

def lower := reply (w.r.u.C.lower.restrict w.r.b.generators) w.result.data

def input := pair w.r.saved (pair w.lower w.tail)

def output := returned (reply w.r.u.z.r.M (Job.liftClipped w.r.u.C w.r.b w.result).data) w.tail

def command := false :: w.output

theorem strip {α : Type} {Γ : Context α} {x : α → Bits} {b : Bool}
    (h : Word Γ (fun i => b :: x i)) : Word Γ x :=
  (h.drop (Num.const _ 1)).congr (fun _ => rfl)

theorem execute : Transform input command := by
  intro α Γ f h
  obtain ⟨hs,hg⟩ := readPair h
  obtain ⟨hl,ht⟩ := readPair hg
  obtain ⟨hx,hr⟩ := readPair (strip hs)
  have hb := strip (readPair (strip hr)).1
  have hv := (Request.read (fun i => (f i).r.u.z.r) hx).2.2.2.2.1
  have hy := (Change.parts hv (fun i => (f i).r.b) hb).2
  have hw := Solvable.shift (fun i => cover (f i).r.u.z.r.M)
    (fun i => (listGroup (f i).r.b.generators).subtype)
    (fun i => (f i).r.b.rep) (fun i => (f i).result.data) hv.degree hy hl
  exact (Word.const Γ [false,false]).append (writePair hw ht)

end Shift

def relay (E : Rule) :=
  prepare (fun p : Bits × Bits => pair p.1 p.2) (fun p => flag p.1 p.2)
    (branch (basic (fun p : Bits × Bits => pair p.1 p.2) (fun p => false::true::p.2)) E)

theorem relay_effective {E : Rule} (h : Effective E) : Effective (relay E) := by
  apply Effective.before
  · exact fun _ hx => bringForward hx
  refine Effective.choose ?_ h
  apply Effective.basic_rule
  exact fun _ hx => (Word.const _ [false,true]).append (readPair hx).2

def skip (E : Rule) : Rule :=
  fun x y => ∃ a b, x = pair a [] ∧ y = false::b ∧ E a b

theorem skip_effective {E : Rule} (h : Effective E) : Effective (skip E) := by
  intro α Γ x y hxy hx
  choose a b he hf hg using hxy
  rw [funext he] at hx
  rw [funext hf]
  exact (Word.bit Γ false).append (h hg (readPair hx).1)

def start (A : Family k) (E : Rule) : Rule :=
  prepare Request.input (fun r => r.tagged k)
    (branch (basic (fun z : SmallRequest k => z.r.input) (fun z => z.command A))
      (prepare Positive.input Positive.tag (branch (basic Upper.input Upper.command) (skip E))))

def unpack (x : Bits × Bits × Bits) := pair x.1 (pair x.2.1 x.2.2)

def inspect (x : Bits × Bits × Bits) := x.2.1.headD false :: unpack (x.1,x.2.1.tail,x.2.2)

theorem inspect_word : Transform unpack inspect := by
  intro α Γ f h
  obtain ⟨hx,hg⟩ := readPair h
  obtain ⟨hv,ht⟩ := readPair hg
  have tag := hv.iteTop (Word.bit Γ true) (Word.bit Γ false)
  have rest : Word Γ (fun i => (f i).2.1.tail) :=
    (hv.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  apply (tag.append (writePair hx (writePair rest ht))).congr
  intro i
  unfold inspect unpack
  cases (f i).2.1.headD false <;> rfl

def resume : Rule :=
  prepare unpack inspect (branch (basic Residual.input Residual.command)
    (basic unpack (fun x => false :: returned [false] x.2.2)))

def rules (A : Family k) (E : Rule) : Rules where
  down := branch (branch (relay (basic Shift.input Shift.command)) (relay resume)) (start A E)
  up x b c := c = flagged x b

theorem implement (tw : RAM.Quartic.Nonunit.Twist) (ev : Evaluates)
    {A : Family k} (a : SmallProgram A) {E : Rule} (h : Effective E) :
    Implements (rules A E) where
  down := by
    change Effective _
    apply Effective.choose
    · apply Effective.choose
      · exact relay_effective (Effective.basic_rule Shift.execute)
      apply relay_effective
      apply Effective.before inspect_word
      apply Effective.choose (Effective.basic_rule (Residual.execute tw ev))
      apply Effective.basic_rule
      intro α Γ f hx
      exact (Word.const Γ [false,false]).append
        (writePair (Word.bit Γ false) (readPair (readPair hx).2).2)
    · exact Effective.before (Request.test k) (Effective.choose (Effective.basic_rule a.command)
        (Effective.before (Positive.expose tw) (Effective.choose
          (Effective.basic_rule Upper.execute) (skip_effective h))))
  up := by
    intro α Γ x y z e hx hy
    exact (flagged_word hx hy).congr fun i => (e i).symm

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
