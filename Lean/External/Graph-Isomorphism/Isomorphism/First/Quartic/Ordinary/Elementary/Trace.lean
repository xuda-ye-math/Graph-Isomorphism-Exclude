module

public import Isomorphism.First.Quartic.Ordinary.Regular.Controller

@[expose] public section

/-!
# Relabeling actual port calls without extra machine steps

A structural transcript may use a dependent ticket type. Only tickets
on the evaluated path need an image. Matching the request and reply words
on that path gives the very same evaluation on the physical channel.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Eval Stores)

section Channel

variable {X Y E : Type*} {C : Channel X E} {D : Channel Y E}
    {p : Block} {s t : Stores E} {l : List X} {n : ℕ}

private theorem clean (same : C.stop = D.stop) (h : C.Good t) : D.Good t := by
  intro a
  rw [← same]
  exact h a

theorem relabel (h : Eval C p s t l n) (stop : C.stop = D.stop) (keep : C.saved = D.saved)
    (log : X → List Y)
    (matchCall : ∀ x ∈ l, ∃ y, log x = [y] ∧ C.request x = D.request y ∧ C.reply x = D.reply y) :
    Eval D p s t (l.flatMap log) n := by
  induction h with
  | basic run ht => exact .basic run (clean stop ht)
  | call x w =>
    obtain ⟨y,hy,hq,hr⟩ := matchCall x (List.mem_singleton_self _)
    have hb : C.before x w = D.before y w := by
      funext a
      change (C.request x a).set C.saved w = (D.request y a).set D.saved w
      rw [hq,keep]
    have ha : C.after x w = D.after y w := by
      funext a
      change (C.reply x a).set C.saved w = (D.reply y a).set D.saved w
      rw [hr,keep]
    rw [List.flatMap_singleton,hy,hb,ha]
    exact .call y w
  | seq _ _ ih jh =>
    rw [List.flatMap_append]
    exact (ih fun x hx => matchCall x (List.mem_append_left _ hx)).seq
      (jh fun x hx => matchCall x (List.mem_append_right _ hx))
  | branch test _ ih => exact .branch test (ih matchCall)
  | stop ht test => exact .stop (clean stop ht) test
  | step ht test _ _ ih jh =>
    rw [List.flatMap_append]
    exact .step (clean stop ht) test
      (ih fun x hx => matchCall x (List.mem_append_left _ hx))
      (jh fun x hx => matchCall x (List.mem_append_right _ hx))

end Channel

universe u v

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node)
    {m d : ℕ} {p : Block} {input output : Bits}
    {limit charge : ℕ} {X : Type*} {ask answer : X → Bits} {path : List X}

theorem from_schedule (log : X → List (Wire.Label B Q x))
    (ports : ∀ i ∈ path, ∃ e, log i = [e] ∧ ask i = W.ask x e ∧ answer i = W.reply P f x e)
    (runs : ∀ w : Bits, w.length ≤ limit →
      ∃ n, Eval (schedule m d ask answer) p (held input w) (held output w) path n ∧ n ≤ charge) :
    Run W P f x m d p input output ((path.flatMap log).filterMap Sum.getLeft?)
      ((path.flatMap log).flatMap (Wire.requests P f x)) limit charge := by
  refine ⟨path.flatMap log,rfl,rfl,fun w hw => ?_⟩
  obtain ⟨n,hr,hn⟩ := runs w hw
  refine ⟨n,relabel (D := W.channel P f x m d) hr rfl rfl log ?_,hn⟩
  intro i hi
  obtain ⟨e,he,hq,hv⟩ := ports i hi
  exact ⟨e,he,congrArg slot hq,congrArg slot hv⟩

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
