module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Resources

@[expose] public section

/-!
# Paying for an active replay without a circular question bound

Each physical event accounts either for a child visit or for one
external request. Only replies are kept on the replay tape. In
particular no bound on the size of an intermediate request, or on
the caller's running time, is used to construct the routine.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular Regular.ElementaryControl Regular.Comparison
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Regular.ElementaryControl.Cost

open GI.Quartic.Large.Linear
open Regular.Layers

variable {a : Site} {layer : Routine} {N : ℕ}

theorem trace_length
    (l : List (Wire.Label a.B (a.R.Request a.t.rules) a.node)) :
    l.length ≤ (l.filterMap Sum.getLeft?).length +
      (l.flatMap (Wire.requests a.P a.f a.node)).length := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih =>
    cases z <;> simp only [List.length_cons,List.filterMap_cons,List.flatMap_cons,
      Sum.getLeft?,Wire.requests,List.length_append,List.length_nil,List.cons_append] <;> omega

theorem count_log {x : Window a} {q : x.Question} (h : Live x q)
    {b : Elementary.Branch q.request.task x.F} (hb : q.request.branch = b)
    (l : List (Wire.Label a.B (a.R.Request a.t.rules) a.node))
    (hc : l.filterMap Sum.getLeft? = (x.result q b).children)
    (hq : l.flatMap (Wire.requests a.P a.f a.node) = (x.result q b).queries) :
    l.length ≤ events a := by
  have ht := trace_length (a := a) l
  rw [hc,hq] at ht
  exact ht.trans (h.chosen_count hb)

def source (a : Site) (input answer : Bits) (log : Layers.Script) : Layers.Source :=
  ⟨a.d,a.hd,input,answer,log⟩

theorem pay (h : Resources a layer N) (input answer : Bits) (log : Layers.Script)
    (hi : input.length ≤ Initial.incoming a.t layer N)
    (hl : log.length ≤ events a)
    (hr : ∀ z ∈ log, z.2.length ≤ allowance a.t N) :
    (source a input answer log).wideSize + layer.fee N ≤ price a.t layer N := by
  have ht := Initial.tape_length log Prod.fst Prod.snd _ hr
  have he : log.map (fun z => (z.1,z.2)) = log := List.map_id log
  rw [he] at ht
  have hlog := hl.trans h.count
  have base := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h.cap.degree 2)
    h.cap.scale) h.cap.work
  have before := Nat.add_le_add (Nat.add_le_add base hi) hlog
  exact Nat.add_le_add_right
    (Nat.add_le_add before (ht.trans (Nat.mul_le_mul_right _ hlog))) _

end Regular.ElementaryControl.Cost

end GI.Quartic.OrdinaryRAM
