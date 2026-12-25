module

public import GITheory.FPT.Ledger
public import GIReduce.Abelian.Types.Ordinary.Quartic.Jobs
public import GIReduce.Bound.Ordinary.Nonprincipal.Execution

@[expose] public section

/-!
# Preliminary actions on actual charts

The gate records the hypotheses obtained from earlier replies. It is
used only to justify denotations, never to decide which program runs.
Both the three-stage bound and output compression hold on every trace.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.FiniteAlgebra.Transport GI.Tasks

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
  [DecidableEq H] {n : ℕ} (C : Chart H Q I n)
  (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)

def packed (a : Tables.Answer H) : Tables.Answer H :=
  a.map fun b => ⟨C.view.reduce b.generators,b.rep⟩

theorem packed_compact (a : Tables.Answer H) : Tables.Compact n (C.packed a) := by
  intro z he
  obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp he
  simpa only [Fintype.card_fin] using C.view.reduce_bound b.generators

theorem packed_exact (a : Tables.Answer H) : answers (C.packed a) = answers a := by
  cases a with
  | none => rfl
  | some b =>
    change RightSet (listGroup (C.view.reduce b.generators)) b.rep = _
    rw [C.view.reduce_eq]
    rfl

variable [DecidableEq I]

def gated (s : Stage H H H) (a : s.Reply) : Prop :=
  gate → Stage.Good q (C.denotedCenter q) s a

abbrev transcript := C.run C.computed r M

theorem gated_correct (spec : gate → Spec r q (C.denotedCenter q) (C.transcript r M))
    (f : ∀ s : Stage H H H, s.Reply)
    (hf : ∀ s ∈ (C.transcript r M).requests f, C.gated q gate s (f s))
    (hg : gate) :
    r.Good q (C.packed ((C.transcript r M).run f)) ∧
    Tables.Compact n (C.packed ((C.transcript r M).run f)) := by
  refine ⟨?_,C.packed_compact _⟩
  rw [Request.Good,C.packed_exact]
  exact (spec hg).correct f (fun s hs => hf s hs hg)

universe u v

variable {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
  {B : Branch.{u,v,0}} {x : B.Node}
  (go : B.Calls (fun z : R.Request c => z.val.Reply) x) (m work calls : ℕ)

abbrev handlers :=
  GI.Abelian.Preliminary.Controller go (C.transcript r M) (C.gated q gate)
    (GI.CFSG.Scale.ledger * m) m (work / 3) (calls / 3)

def stageAction (t : C.handlers r M q gate go m work calls)
    (spec : gate → Spec r q (C.denotedCenter q) (C.transcript r M))
    (hk : (B.label x).kind = .preliminary) (hm : B.mass x = m)
    (finish : r.Reply → B.Reply x)
    (sound : ∀ a, (gate → r.Good q a ∧ Tables.Compact n a) → B.Good x (finish a)) :
    Branch.Action go work calls := by
  have ha : ((GI.CFSG.Scale.ledger * m : ℕ) : ℝ) ≤ GI.CFSG.Scale.ledger * B.mass x := by
    rw [hm,Nat.cast_mul]
  have hb : (m : ℝ) ≤ 2048 * B.mass x := by
    rw [hm]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  exact (t.action (base := 0) hk ha hb (fun a => finish (C.packed a))
    (fun f => (C.schedule C.computed r M f).1) (fun f => (C.schedule C.computed r M f).2.le)
    (fun f hf => sound _ (C.gated_correct r M q gate spec f hf))).widen go
      ((Nat.zero_add _).le.trans (Nat.mul_div_le _ _)) (Nat.mul_div_le _ _)

end GI.Abelian.Preliminary.Cover.Chart
