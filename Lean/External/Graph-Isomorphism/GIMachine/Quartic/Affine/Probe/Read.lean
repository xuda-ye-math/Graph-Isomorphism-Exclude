module

public import GIMachine.Quartic.Affine.Probe.Bounded
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Read
public import GIMachine.Quartic.Affine.Nonprincipal.View
public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# Transporter output on a completed source orbit

Use the first representative matching the target and the original
ordered Schreier list. The final shortening runs on the numbered points
of the source frame.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Probe

open Formula Image GI.Faithful GI.Vector.Affine GI.Tables.Bounded
open GI.RAM.Quartic
open GI.FiniteAlgebra.Transport (answers)

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (x : Job M)

def reps (y : M.V) (c : ℕ) : Option (List M.G) :=
  let _ := M.coords.decEq
  representatives x.motion y M.gens c

def raw (R : List M.G) : Option (GeneratorCoset M.G) :=
  let _ := M.coords.decEq
  Orbit.read x.motion 0 M.gens R x.target

theorem raw_exact (c : ℕ) (R : List M.G) (hr : reps x 0 c = some R) :
    answers (raw x R) = x.solutions := by
  let _ := M.coords.decEq
  have he : x.motion.act 0 = x.f := funext x.motion_zero
  change answers (Orbit.read x.motion 0 M.gens R x.target) = _
  rw [Orbit.read_exact _ _ _ _ _ M.generated (representatives_valid hr).2,he]
  rfl

variable [DecidableEq P] (u : M.G →* Perm m) (c : ℕ)

theorem source (R : List M.G) (hr : reps x 0 c = some R) :
    output u (x.probe c) = false :: Solvable.reply u (x.finish (raw x R)
      (raw_exact x c R hr)).answer := by
  unfold reps at hr
  unfold Job.probe
  dsimp only
  split
  · next L he =>
      have hh := Option.some.inj (he.symm.trans hr)
      subst L
      rfl
  · next he => exact (Option.some_ne_none R (hr.symm.trans he)).elim

theorem target (hs : reps x 0 c = none) (ht : reps x x.target c ≠ none) :
    output u (x.probe c) = [false,false] := by
  unfold reps at hs ht
  unfold Job.probe
  dsimp only
  split
  · next R he => exact (Option.some_ne_none R (he.symm.trans hs)).elim
  · split
    · rfl
    · next he => exact (ht he).elim

theorem wide (hs : reps x 0 c = none) (ht : reps x x.target c = none) :
    output u (x.probe c) = [true] := by
  unfold reps at hs ht
  unfold Job.probe
  dsimp only
  split
  · next R he => exact (Option.some_ne_none R (he.symm.trans hs)).elim
  · split
    · next R he => exact (Option.some_ne_none R (he.symm.trans ht)).elim
    · rfl

end One

variable {α : Type} {Γ : Context α} {p d m c : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a)) (hc : Num Γ c)
include h v hc

theorem overflow_word (y : ∀ a, (M a).V)
    (hy : Word Γ (fun a => Elimination.row (M a).coords.tests (y a))) :
    Num Γ (fun a => bit (reps (x a) (y a) (c a) = none)) := by
  let _ : ∀ a, DecidableEq (M a).V := fun a => (M a).coords.decEq
  exact overflow (ρ := fun a => (x a).motion) (v := y) (u := u)
    (fun a => (M a).gens) h.degree hc h.perms (compare h v y hy)

set_option maxHeartbeats 500000 in
theorem read_word (R : ∀ a, List (M a).G) (hr : ∀ a, reps (x a) 0 (c a) = some (R a)) :
    Word Γ (fun a => Solvable.reply (u a) (raw (x a) (R a))) := by
  let _ : ∀ a, DecidableEq (M a).V := fun a => (M a).coords.decEq
  let ρ := fun a => (x a).motion
  let s := fun a => (M a).gens
  let y := fun a => (0 : (M a).V)
  let t := fun a => (x a).target
  have hz := Elimination.zero_row (p := p) (V := fun a => (M a).V)
    (fun a => (M a).coords.tests) h.width
  have hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ ρ y u := compare h v y hz
  have hl := Nonprincipal.Direct.orbit (ρ := ρ) (v := y) (f := u)
    s R h.degree hc h.perms hm hr
  have hg := LabelScheme.Schreier.list (ρ := ρ) (x := y) (f := u) hm h.degree R hl s h.perms
  have ht := Nonprincipal.Direct.selected (ρ := ρ) (v := y) (t := t) (f := u)
    R h.degree hl (test h v)
  apply (Word.iteEq ht.count (Num.const Γ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hg ht.data))).congr
  intro a
  dsimp only [raw,Orbit.read,ρ,y,s,t]
  cases (R a).find? (fun g => decide ((x a).motion.act 0 g = (x a).target)) with
  | none => rfl
  | some g =>
    simp only [Option.toList_some,List.map_singleton,List.length_singleton,Nat.one_ne_zero,
      ite_false,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

end GI.RAM.First.Quartic.Inflation.Affine.Probe
