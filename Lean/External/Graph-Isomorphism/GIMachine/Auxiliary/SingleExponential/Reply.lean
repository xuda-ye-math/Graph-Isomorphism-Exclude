module

public import GIMachine.Auxiliary.SingleExponential.Scan
public import GIMachine.Quartic.Elimination.Data

@[expose] public section

/-!
# The physical span reply over a prime field

The wire stores the compressed generator coset and, on success, the
original algebra coordinates of its correcting unit. On failure the
single false bit ends the computation. Only the accepted branch runs
the last two-copy calculation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra
open GI.Auxiliary.SingleExponential Module MulOpposite

structure Job where
  p : ℕ
  [prime : Fact p.Prime]
  G : Type
  [group : Group G]
  [decG : DecidableEq G]
  X : Type
  [letters : Fintype X]
  [decX : DecidableEq X]
  V : Type
  [add : AddCommGroup V]
  [space : Module (ZMod p) V]
  C : Type
  [ring : Ring C]
  [alg : Algebra (ZMod p) C]
  [coeff : Module Cᵐᵒᵖ V]
  [tower : IsScalarTower (ZMod p) Cᵐᵒᵖ V]
  q : GI.Auxiliary.Input (ZMod p) G X V C
  n : ℕ
  u : G →* Perm n
  faithful : Function.Injective u

namespace Job

attribute [instance] prime group decG letters decX add space ring alg coeff tower

variable (j : Job)

abbrev e := Basis.singleton (Fin 1) (ZMod j.p)
abbrev a := j.q.a.map (opLinearEquiv (ZMod j.p))
abbrev cs := (Coordinates.fromBasis j.a).tests
abbrev test (g : j.G) := atLabel j.q j.e g
abbrev probe (g : j.G) := Elimination.result j.cs ((j.test g).map fun u => op u.val)
abbrev front (r : j.q.Reply) := Solvable.reply j.u r.answer

def suffix (r : Corrected j.q) : Bits :=
  r.answer.elim [] (fun v => Elimination.row j.cs (op v.2.val))

def encode (r : Corrected j.q) := j.front r.forget ++ j.suffix r

theorem read (r : j.q.Reply) :
    j.encode (corrected j.q j.e r) = j.front r ++
      if r.answer = none then [] else (j.probe (Solvable.representative r.answer)).drop 1 := by
  rw [encode, front, corrected_exact]
  suffices h : j.suffix (corrected j.q j.e r) =
      if r.answer = none then [] else (j.probe (Solvable.representative r.answer)).drop 1 from
    congrArg (_ ++ ·) h
  change (recover j.q j.e r).elim [] _ = _
  unfold recover
  cases h : r.answer with
  | none => rw [ite_eq_left rfl]; rfl
  | some a =>
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp
      ((success j.q j.e _).mpr (representative j.q r a h))
    rw [ite_eq_right (Option.some_ne_none _), Option.bind_some, hu]
    change _ = (j.probe a.rep).drop 1
    unfold probe test
    rw [hu]
    rfl

end Job

variable {α : Type} {Γ : Context α} {x : α → Job}

def Tests (Γ : Context α) (x : α → Job) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
    ∀ g : ∀ i, (x (e i)).G, Scan.Table Δ (fun i => (x (e i)).u (g i)) →
      Word Δ (fun i => (x (e i)).probe (g i))

theorem accepted (g : ∀ i, (x i).G) (hg : Word Γ (fun i => (x i).probe (g i))) :
    Num Γ (fun i => bit (g i ∈ (x i).q.solutions)) := by
  apply (hg.iteTop (Word.bit _ true) (Word.const _ [])).length.congr
  intro i
  rw [← success (x i).q (x i).e, Job.probe, Job.test]
  cases atLabel (x i).q (x i).e (g i) <;> simp [bit] <;> rfl

theorem recover_word (t : Tests Γ x) (hn : Num Γ (fun i => (x i).n))
    (r : ∀ i, (x i).q.Reply) (hr : Word Γ (fun i => (x i).front (r i))) :
    Word Γ (fun i => (x i).encode (corrected (x i).q (x i).e (r i))) := by
  let P := fun i => (r i).answer = none
  let u := fun i => (x i).u
  let y := fun i => (r i).answer
  have rep := (Solvable.parts u y hn hr).2
  refine cases_word (P := P) (Solvable.absent u y hr) ?_ ?_
  · apply (hr.reindex (@Subtype.val α P)).congr
    intro i
    rw [Job.read, ite_eq_left i.property, List.append_nil]
    rfl
  let f := @Subtype.val α (fun i => ¬P i)
  have w := t (Δ := Γ.reindex f) f id (fun _ _ => rfl)
    (fun i => Solvable.representative (y (f i))) (Word.reindex rep f)
  apply ((hr.reindex f).append (w.drop (Num.const _ 1))).congr
  intro i
  rw [Job.read, ite_eq_right i.property]
  rfl

set_option maxHeartbeats 700000 in
theorem small_word (t : Tests Γ x) (hn : Num Γ (fun i => (x i).n))
    {cap : α → ℕ} (hc : Num Γ cap) (h : ∀ i, Nat.card (x i).G ≤ cap i)
    (gens : PermList Γ (fun i => (x i).q.gens.map (x i).u)) :
    Word Γ (fun i => (x i).encode (Small.solve (x i).q (x i).e (cap i) (h i))) := by
  let u := fun i => (x i).u
  let ys := fun i => Small.labels (x i).q (cap i)
  let k := fun i => (ys i).length
  have labels := ScanRAM.labels u (fun i => (x i).faithful) (fun i => (x i).q.gens)
    hn hc gens h
  have tables := Atom.Probe.entries (l := ys) (f := fun i => u i) labels hn
  have w := t (Δ := Γ.bindFin k) Sigma.fst some (fun _ _ => rfl)
    (fun z => (ys z.1).get z.2) tables
  have probes := accepted (x := fun z : Σ i, Fin (k i) => x z.1)
    (fun z => (ys z.1).get z.2) w
  have answer := ScanRAM.compressed (F := fun i => ZMod (x i).p) (p := fun i => (x i).p)
    (k := fun _ => 1) (V := fun i => (x i).V) (C := fun i => (x i).C)
    (X := fun i => (x i).X) (G := fun i => (x i).G) u (fun i => (x i).faithful) hn hc
    (fun i => (x i).e) (fun i => (x i).q) h gens probes
  exact recover_word t hn (fun i => Small.compressed (x i).q (x i).e (cap i) (h i)) answer

end GI.RAM.Auxiliary.SingleExponential
