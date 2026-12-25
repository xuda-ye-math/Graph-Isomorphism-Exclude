module

public import GIReduce.Bound.LogSquared.OrbitCell.Frame
public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Restore

@[expose] public section

/-!
# Restoring the full kernel and shifting the marked solution
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Affine.Marker
open GI.Vector.Affine GI.FiniteAlgebra Subgroup GI.Sift
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} {w : x.Seed}
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)
    (z : Marker w (w.orbitRep s O))
open GI.Faithful GI.FiniteAlgebra.Transport
variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

variable (D : w.Orbit s)
    (r : (frame s O z hs hn).Raw)

def pullback : Option (GeneratorCoset (w.OrbitStab s O)) :=
  (through s O z hs hn D).pull r

theorem pullback_short (a : GeneratorCoset (w.OrbitStab s O))
    (ha : pullback s O z hs hn D r = some a) :
    a.generators.length ≤ Nat.card P * Nat.card P :=
  (through s O z hs hn D).pull_short r a ha

theorem pullback_exact (hr : (job s O z hs hn D).Good r) :
    answers (pullback s O z hs hn D r) = w.orbitHits s O D :=
  by
    have h : (through s O z hs hn D).job.Good r := by
      change answers r = _ ∧ _ at hr
      change answers r = _ ∧ _
      refine ⟨?_,hr.2⟩
      rw [hr.1]
      ext g
      change (w.orbitSystem s).localOffset O ((lifts s O z).pick g) = w.orbitAim s O D ↔
        (w.orbitSystem s).localOffset O ((lifts s O z).pick g) = w.orbitAim s O D
      exact Iff.rfl
    exact ((through s O z hs hn D).pull_good r h).1.trans (w.orbitInput_exact s O hs hn D)

theorem lifted_length {a : GeneratorCoset (w.OrbitStab s O)}
    (ha : (through s O z hs hn D).lifted r = some a) :
    a.generators.length ≤ width s O z * width s O z + Fintype.card P ^ 2 :=
  (through s O z hs hn D).lifted_length r ha

def entry : N.Raw :=
  Dispatch.Result.shift (w.OrbitStab s O).subtype (w.orbitSend s O D) (pullback s O z hs hn D r)

theorem entry_short (a : GeneratorCoset N.G)
    (ha : entry s O z hs hn D r = some a) :
    a.generators.length ≤ Nat.card P * Nat.card P := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [List.length_map]
  exact pullback_short s O z hs hn D r b hb

theorem entry_exact (hr : (job s O z hs hn D).Good r) :
    answers (entry s O z hs hn D r) = (w.orbitSystem s).table x.target O D := by
  rw [entry,Dispatch.Result.shift_exact,pullback_exact s O z hs hn D r hr]
  exact w.orbitHits_image s O D

end GI.LogSquared.Affine.Marker
end
