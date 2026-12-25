module

public import GIReduce.Bound.LogSquared.Labels.Ask
public import GIReduce.Table.Fixed.Joint.Forward

@[expose] public section

/-!
# Relaying the joint-image computation

Each internal question has a trivial auxiliary group. Erase that
factor and restore it after the single root call. The local fee is
separate from the cost of the inner comparison.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Labels
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)

open GI.Tables.Fixed
variable {S} (h : Margin S F c w u N) (Z : LocalBase d)
    (hz : Z.degree ≤ allowance d N) (r : Rates) (x : Tables.Input (G × Z.group))
    (fee : ℕ) (f : Inputs F c w u)

def relay (q : Joint.Request R Z r x) : Dialogue F c w u q.val.Reply :=
  (ask h (Joint.question Z q.val) hz fee).bind fun y =>
    .done (Joint.restore Z q.val s y)

def replies : Replies (addAuxiliary R Z) (Joint.internal r) x :=
  Query.induced (relay h Z hz r x fee) f

variable {α : Type} (p : Cmd (addAuxiliary R Z) (Joint.internal r) x α)

def lift : Dialogue F c w u α := p.substitute (relay h Z hz r x fee)

theorem run : (lift h Z hz r x fee p).run f = p.run (replies h Z hz r x fee f) :=
  Query.run_substitute _ _ _

theorem checked (ok : Checks f (lift h Z hz r x fee p)) :
    Valid (replies h Z hz r x fee f) p := by
  unfold Checks lift at ok
  rw [Query.requests_substitute] at ok
  intro q hq
  apply Joint.restore_good Z q.val (Joint.trivial_degree R Z r x q)
  apply good h (Joint.question Z q.val) hz fee f
  intro a ha
  apply ok a
  refine List.mem_flatMap.mpr ⟨q,hq,?_⟩
  rw [relay,Query.requests_bind,Query.requests,List.append_nil]
  exact ha

theorem trace :
    let g := replies h Z hz r x fee f
    ((lift h Z hz r x fee p).requests f).length = (p.requests g).length ∧
    (lift h Z hz r x fee p).localCost f = p.localCost g + (p.requests g).length*fee := by
  unfold lift
  rw [Query.requests_substitute,Query.localCost_substitute]
  dsimp only [replies]
  generalize p.requests (Query.induced (relay h Z hz r x fee) f) = qs
  constructor
  · rw [List.length_flatMap]
    simp only [relay,Query.requests_bind,Query.requests,List.append_nil,
      show ∀ q : Tables.Question d (G × Z.group), ((ask h (Joint.question Z q) hz fee).requests f).length = 1 from
        fun q => (price h (Joint.question Z q) hz fee f).2.1]
    simp
  simp only [relay,Query.localCost_bind,Query.localCost,add_zero,show ∀ q : Tables.Question d (G × Z.group), (ask h (Joint.question Z q) hz fee).localCost f = fee from
    fun q => (price h (Joint.question Z q) hz fee f).1]
  simp

end GI.LogSquared.Wide.Labels
end
