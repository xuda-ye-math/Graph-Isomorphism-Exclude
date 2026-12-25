module

public import Isomorphism.SingleExponential.Auxiliary.History.Test

@[expose] public section

/-!
# Identity and generator checks at a common endpoint

A proper question retains the complete preimage basis and the
current target image. On success the identity unit and normalized
ordered list can be recovered by repeating the same tests.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.HistoryRAM

open Formula First First.Image GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular BasisRAM
open GI.Auxiliary.SingleExponential.History

namespace Port.Point

variable {q : Port} (u : q.Point)

abbrev covers (S : Set q.G) := S ⊆ q.R.history u.C u.y q.A
abbrev inspect {S : Set q.G} (hs : u.covers S) :=
  q.f.inspect u.rows.list u.rows.span q.d u.y hs

def question {S : Set q.G} (hs : u.covers S) (hm : q.R.history u.C u.y q.A ≠ Set.univ) :
    Branch q.A q.R.x S q.n := by
  rw [covers,q.R.projected] at hs
  rw [q.R.projected] at hm
  exact ⟨u.target,q.R.pull u.C,u.e,q.R.size _ _ _ _ u.rows.span,
    q.f.support.cross.mono (Set.Subset.refl _) (q.R.pull_le u.C),hm,hs⟩

theorem success {S : Set q.G} (hs : u.covers S) (o : u.Origin)
    (ht : u.trial = Supports.Trial.pass o) : u.inspect hs = .inr o := by
  unfold inspect Endpoint.inspect
  dsimp only
  rw [show q.f.support.update q.f.gens q.f.full u.reader = _ from ht]

theorem failure {S : Set q.G} (hs : u.covers S) (hm : q.R.history u.C u.y q.A ≠ Set.univ)
    (ht : u.trial = Supports.Trial.proper hm) : u.inspect hs = .inl (u.question hs hm) := by
  unfold inspect Endpoint.inspect
  dsimp only
  rw [show q.f.support.update q.f.gens q.f.full u.reader = _ from ht]
  rfl

variable (o : u.Origin) (ht : u.trial = Supports.Trial.pass o)
include ht

theorem selected : u.reader.get 1 = some o.unit ∧
    q.f.gens.map (fun g => (u.reader.get g).map (shifted o.unit)) = o.lifts.rows.map some :=
  output q.f.support _ q.f.full u.reader o ht

theorem length : o.lifts.rows.length = q.f.gens.length := choice_length (u.selected o ht).2

theorem chosen (j : Fin o.lifts.rows.length) :
    ∃ v, u.reader.get (q.f.gens.get (j.cast (u.length o ht))) = some v ∧
      shifted o.unit v = o.lifts.rows.get j :=
  Option.map_eq_some_iff.mp (choice_at (u.selected o ht).2 j)

end Port.Point

namespace Test

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Port} {u : ∀ i, (q i).Point} (h : Test Γ q u)
include h

theorem accepted : Num Γ (fun i => bit (u i).accepts) := by
  let k := fun i => (q i).f.gens.length
  have c := h.liftFin k
  exact bit_and (h.present _ h.identity)
    (allFin (P := fun i j => ((u i).reader.get ((q i).f.gens.get j)).isSome = true)
      h.input.count (c.present _ (c.get Sigma.snd (Num.finIndex Γ k))))

variable (o : ∀ i, (u i).Origin) (ht : ∀ i, (u i).trial = Supports.Trial.pass (o i))
include ht

theorem unit : Word Γ (fun i => (q i).vec (o i).unit.val) :=
  h.recover _ h.identity (fun i => (o i).unit) (fun i => ((u i).selected (o i) (ht i)).1)

theorem entry (j : ∀ i, Fin (o i).lifts.rows.length) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (q i).vec ((o i).lifts.rows.get (j i))) := by
  let k := fun i => (j i).cast ((u i).length (o i) (ht i))
  choose v hv he using fun i => (u i).chosen (o i) (ht i) (j i)
  have a := h.recover _ (h.get k hj) v hv
  have b := BasisRAM.inverse h.input.common (fun i => (o i).unit) (h.unit o ht)
  exact (h.input.common.mul _ _ a b).congr fun i => congrArg (q i).vec (he i)

theorem lifts : Word Γ (fun i => (q i).rows (o i).lifts.rows) := by
  let k := fun i => (o i).lifts.rows.length
  have hk : Num Γ k := h.input.count.congr fun i => ((u i).length (o i) (ht i)).symm
  exact list_rows (b := fun i => (q i).c) (r := fun i => (o i).lifts.rows) hk
    ((h.liftFin k).entry (fun z => o z.1) (fun z => ht z.1) Sigma.snd (Num.finIndex Γ k))

end Test

end GI.RAM.Auxiliary.SingleExponential.HistoryRAM
