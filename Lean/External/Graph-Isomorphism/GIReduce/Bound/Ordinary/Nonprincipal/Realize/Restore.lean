module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Frame
public import GIReduce.Bound.Ordinary.Elementary.Pull

@[expose] public section

/-!
# Recovering a complete orbit cell from a local affine reply

Clip the untrusted local list before lifting and adjoin the whole
permutation kernel. After shortening on the stabilizer, shift by the
chosen orbit transporter. The output bounds hold on all replies.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f) (D : w.Orbit s)
    (r : (w.orbitFrame s O hs hn).Raw)

def orbitRestore : Option (GeneratorCoset (w.OrbitStab s O)) :=
  (w.orbitThrough s O hs hn D).pull r

theorem orbitRestore_short (a : GeneratorCoset (w.OrbitStab s O))
    (ha : w.orbitRestore s O hs hn D r = some a) :
    a.generators.length ≤ Nat.card P * Nat.card P :=
  (w.orbitThrough s O hs hn D).pull_short r a ha

theorem orbitRestore_exact (hr : (w.orbitJob s O hs hn D).Good r) :
    answers (w.orbitRestore s O hs hn D r) = w.orbitHits s O D :=
  by
    have h : (w.orbitThrough s O hs hn D).job.Good r := by
      change answers r = _ ∧ _ at hr
      change answers r = _ ∧ _
      refine ⟨?_,hr.2⟩
      rw [hr.1]
      ext g
      change (w.orbitSystem s).localOffset O ((w.orbitLifts s O).pick g) = w.orbitAim s O D ↔
        (w.orbitSystem s).localOffset O ((w.orbitLifts s O).pick g) = w.orbitAim s O D
      exact Iff.rfl
    exact ((w.orbitThrough s O hs hn D).pull_good r h).1.trans (w.orbitInput_exact s O hs hn D)

theorem orbitLifted_length {a : GeneratorCoset (w.OrbitStab s O)}
    (ha : (w.orbitThrough s O hs hn D).lifted r = some a) :
    a.generators.length ≤ w.orbitWidth s O * w.orbitWidth s O + Fintype.card P ^ 2 :=
  (w.orbitThrough s O hs hn D).lifted_length r ha

def orbitEntry : N.Raw :=
  Dispatch.Result.shift (w.OrbitStab s O).subtype (w.orbitSend s O D) (w.orbitRestore s O hs hn D r)

theorem orbitEntry_short (a : GeneratorCoset N.G)
    (ha : w.orbitEntry s O hs hn D r = some a) :
    a.generators.length ≤ Nat.card P * Nat.card P := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [List.length_map]
  exact w.orbitRestore_short s O hs hn D r b hb

theorem orbitEntry_exact (hr : (w.orbitJob s O hs hn D).Good r) :
    answers (w.orbitEntry s O hs hn D r) = (w.orbitSystem s).table x.target O D := by
  rw [orbitEntry,Dispatch.Result.shift_exact,w.orbitRestore_exact s O hs hn D r hr]
  exact w.orbitHits_image s O D

def restoreOrbitCell (hr : (w.orbitJob s O hs hn D).Good r) : w.OrbitCell s O D where
  answer := w.orbitEntry s O hs hn D r
  exact := w.orbitEntry_exact s O hs hn D r hr
  short := w.orbitEntry_short s O hs hn D r

end GI.Vector.Affine.Job.Seed
