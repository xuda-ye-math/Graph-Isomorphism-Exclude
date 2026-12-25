module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Start
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Trace
public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Bounded
public import Isomorphism.First.Quartic.Ordinary.Layers.Event

@[expose] public section

/-!
# Compiling a comparison with only external questions

The replay loop receives the exact caller's suffix. We measure its
size together with the reply tape, and then use the register growth
lemma to account for the returned state. Thus the same polynomial
bounds execution time and the word passed to the two restorations.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Layers

variable {a : Site} (p : Plan a)

def source : Source where
  d := a.d
  hd := a.hd
  v := p.root
  answer := p.state p.start
  log := p.external.map fun q => (a.visible.question q,RowFocus.answer a q)

theorem entry_bound {l : Layers.Script} (q : Bits × Bits) (hq : q ∈ l) :
    q.2.length ≤ (tape l).length := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    rw [show tape (v :: l) = Driver.frame v.2 ++ tape l from rfl,
      List.length_append,Driver.frame_length]
    rcases List.mem_cons.mp hq with e | h
    · subst q
      omega
    exact (ih h).trans (Nat.le_add_left _ _)

theorem result_bound {k n N : ℕ} (r : Routine)
    (h : ElementaryControl.ConfinedRun a.visible a.f k a.d r p.root (p.state p.start)
      p.external n N) :
    (p.state p.start).length ≤ (source p).wideSize + r.fee N := by
  obtain ⟨j,run,hj⟩ := h [] (Nat.zero_le _)
  rw [held_empty,held_empty] at run
  have g := ActiveCharges.growth run (witness k a.d) (i := 0) (by change 0 ≠ 34+k; omega)
  have hx : p.root.length ≤ (source p).wideSize := by
    simp only [Source.wideSize,source]
    omega
  have hy : ∀ q ∈ p.external, (RowFocus.answer a q).length ≤ (source p).wideSize := by
    intro q hq
    have mem : (a.visible.question q,RowFocus.answer a q) ∈ (source p).log :=
      List.mem_map_of_mem (f := fun t => (a.visible.question t,RowFocus.answer a t)) hq
    exact (entry_bound _ mem).trans (Nat.le_add_left _ _)
  exact (g _ hx hy).1.trans (Nat.add_le_add_left hj _)

theorem compile {ok : Source → Prop} (next : Source.NextWide ok)
    (k : ℕ) {fee : ℕ → ℕ} (hf : Poly fee) :
    ∃ r : Routine, ∀ {a : Site} (p : Plan a) (limit N : ℕ),
      ok (source p) → p.children = [] → 1 ≤ N →
      (source p).wideSize + space limit p.root.length ≤ fee N →
      Start p r k limit N := by
  obtain ⟨A,b,cap⟩ := monomial hf
  obtain ⟨r,go⟩ := next.compileBounded k A b
  let v := ElementaryControl.submitter r
  obtain ⟨C,d,bound⟩ := monomial ((hf.add (routine_poly r)).add (routine_poly v))
  refine ⟨⟨v.code,C,d⟩,?_⟩
  intro a p limit N real free hn price
  have h : ElementaryControl.ConfinedRun a.visible a.f k a.d r p.root (p.state p.start)
      p.external (space limit p.root.length) N :=
    go (source p) real p.external a.visible.question (RowFocus.answer a) rfl N _
      (price.trans (cap N hn))
  have total : fee N + r.fee N + v.fee N ≤ C*N^d := bound N hn
  refine ⟨(result_bound p r h).trans (le_trans ?_ total),?_⟩
  · exact (Nat.add_le_add_right ((Nat.le_add_right _ _).trans price) _).trans
      (Nat.le_add_right _ _)
  rw [free]
  exact (h.execute a.P a.node).weaken le_rfl ((Nat.le_add_left _ _).trans total)

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

