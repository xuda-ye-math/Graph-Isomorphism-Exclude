module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Compile
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Price
public import Isomorphism.First.Quartic.Large.Second.Lengths

@[expose] public section

/-!
# The cost of replaying a focused comparison

The layer bound controls the incoming row packet. The semantic call
bound controls the number of frames. Each short answer is measured
in its actual wire numbering, including the source permutation domain
and the uncompressed list. No request-size hypothesis is used.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Layers

open GI.Quartic.Large.Whole (wires wires_poly reply_size)

def power (p : GI.Bound.Monomial) (N : ℕ) := N^(p.param+p.size)

theorem power_poly' (p : GI.Bound.Monomial) : Poly (power p) := power_poly _

theorem power_le {d N : ℕ} (p : GI.Bound.Monomial) (j : Internal d)
    (hp : (Scales.mk d).P ≤ N) (hj : j.measure ≤ N) :
    p.eval (Scales.mk d).P j.measure ≤ power p N := by
  rw [power,Nat.pow_add]
  exact p.monotone hp hj

def incoming (t : Raised.Plan) (layer : Routine) (N : ℕ) :=
  (3+layer.A) * N^(1+(t.domain.param+t.domain.size)*3950+layer.b)

def calls (t : Raised.Plan) := power (Raised.comparisonCalls t.a t.domain t.rates)
def response (t : Raised.Plan) (N : ℕ) := wires (power t.rules.prices.bits N)

def price (t : Raised.Plan) (layer : Routine) (N : ℕ) :=
  2+N+N+N+incoming t layer N+calls t N+calls t N*(2*response t N+1) +
    space (layer.fee N) (incoming t layer N)

theorem incoming_poly (t : Raised.Plan) (layer : Routine) : Poly (incoming t layer) :=
  (Poly.const _).mul (power_poly _)

theorem response_poly (t : Raised.Plan) : Poly (response t) :=
  wires_poly.comp (power_poly' _)

theorem price_poly (t : Raised.Plan) (layer : Routine) : Poly (price t layer) := by
  have r := incoming_poly t layer
  have c : Poly (calls t) := power_poly' _
  have b := ((Poly.const 2).add Poly.input).add Poly.input
  have z := ((b.add Poly.input).add r).add c
  have tape := c.mul (((Poly.const 2).mul (response_poly t)).add (Poly.const 1))
  exact (z.add tape).add ((((Poly.const 2).mul r).add (Poly.const 2)).add (routine_poly layer))

theorem tape_length {X : Type*} (l : List X) (ask reply : X → Bits) (n : ℕ)
    (h : ∀ q ∈ l, (reply q).length ≤ n) :
    (tape (l.map (fun q => (ask q,reply q)))).length ≤ l.length*(2*n+1) := by
  induction l with
  | nil => simp [tape]
  | cons q l ih =>
    have hq := h q List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold tape at ht ⊢
    simp only [List.map_cons,List.flatMap_cons,List.length_append,
      List.length_cons,Driver.frame_length]
    rw [Nat.succ_mul l.length]
    omega

theorem pay {a : Site} (p : Plan a) {layer : Routine} {N : ℕ}
    (hd : a.d ≤ N) (hs : (Scales.mk a.d).W ≤ N) (hw : Timing.work a.d ≤ N)
    (hr : p.root.length ≤ incoming a.t layer N) (hl : p.external.length ≤ calls a.t N)
    (hy : ∀ q ∈ p.external, (RowFocus.answer a q).length ≤ response a.t N) :
    (source p).wideSize + space (layer.fee N) p.root.length ≤ price a.t layer N := by
  have ht := tape_length p.external a.visible.question (RowFocus.answer a) _ hy
  have base := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd 2) hs) hw
  have before := Nat.add_le_add (Nat.add_le_add base hr) hl
  rw [Source.wideSize,source]
  simp only [List.length_map]
  exact Nat.add_le_add (Nat.add_le_add before (ht.trans (Nat.mul_le_mul_right _ hl)))
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _) _)

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

