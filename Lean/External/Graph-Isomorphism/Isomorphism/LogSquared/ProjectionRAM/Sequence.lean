module

public import Isomorphism.LogSquared.ProjectionRAM.Values
public import Isomorphism.LogSquared.ProjectionRAM.First

@[expose] public section

/-! # The plan determines every row before any pair is processed -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}

namespace Site
variable (s : Step j) {B : x.x.Slice}

structure Sequence (s : Step j) {B : x.x.Slice} (P : Chain 0 B) where
  top : x.x.Slice
  full : top.group = ⊤
  rows : List (Site x)
  bottom : x.x.t.AtSlice B
  short : x.x.short bottom.data
  schedule : plan P = Driver.frame (slice top) ++ frames line rows
  count : rows.length + 1 = P.levels
  flow : Flow s rows (x.x.pairs (entry x.x.t top full).data) (x.x.pairs bottom.data)

def sequence : {B : Slice x.x.t.J} → x.x.t.J.cover.denominator ≤ B.group →
    (P : Chain 0 B) → Sequence (x := x) s P
  | B, _, .done .(B) ht =>
    ⟨B,ht,[],entry x.x.t B ht,fun _ => entry_length ht,by rw [plan];simp [frames],
      rfl,empty s _⟩
  | B, hb, .step .(B) a m next =>
    let t := sequence (hb.trans a.strict.le) next
    let v : Site x := ⟨B,a.upper,hb,a.strict.le,m,t.bottom,t.short⟩
    let r := s v
    ⟨t.top,t.full,t.rows ++ [v],r.out,r.short,by
      rw [plan,t.schedule,First.Quartic.LabelStack.frames_append,List.append_assoc]
      simp only [frames,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl,by rw [List.length_append,List.length_singleton,t.count,Chain.levels],
      Flow.push s v t.flow⟩

def route (x : One j) := Chain.build 0 (Slice.start x.x.t.J) le_rfl

def record (x : One j) := sequence (x := x) s le_rfl (route x)

def transcript (x : One j) : Transcript x :=
  let b := record s x
  ⟨x.x.t.finishPairs b.bottom.data,b.bottom.finish.1,
    b.rows.flatMap fun a => (s a).log⟩

end Site

end GI.LogSquared.ProjectionRAM
end
