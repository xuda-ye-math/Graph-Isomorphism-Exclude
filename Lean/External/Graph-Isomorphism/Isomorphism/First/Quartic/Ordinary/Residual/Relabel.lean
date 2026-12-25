module

public import Isomorphism.First.Quartic.Ordinary.Residual.Handler

@[expose] public section

/-!
# Replacing typed addresses by their exact bits

The program and both endpoint states stay unchanged. Each charged
entry or callback has the same cost and the same port contents.
Only proof annotations in the log are changed.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Channel Eval Stores)

universe u v w

theorem relabel {X : Type u} {Y : Type v} {E : Type w} {C : Channel X E} {D : Channel Y E}
    (g : X → Y) (hs : C.saved = D.saved) (ht : C.stop = D.stop)
    (ho : ∀ x, C.request x = D.request (g x)) (hi : ∀ x, C.reply x = D.reply (g x))
    {p : Block} {s t : Stores E} {l : List X} {n : ℕ}
    (h : Eval C p s t l n) : Eval D p s t (l.map g) n := by
  have clean {a : Stores E} (ha : C.Good a) : D.Good a :=
    fun i => by rw [← ht]; exact ha i
  induction h with
  | basic run done => exact .basic run (clean done)
  | call x w =>
    have h₁ : C.before x w = D.before (g x) w := by unfold Channel.before; rw [hs, ho]
    have h₂ : C.after x w = D.after (g x) w := by unfold Channel.after; rw [hs, hi]
    rw [h₁,h₂]
    exact .call _ _
  | seq _ _ ih ir =>
    rw [List.map_append]
    exact .seq ih ir
  | branch test _ ih => exact .branch test ih
  | stop done test => exact .stop (clean done) test
  | step done test _ _ ih ir =>
    rw [List.map_append]
    exact .step (clean done) test ih ir

namespace Wire

variable {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
    (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (x : B.Node) (fee : ℕ)

def pair (z : Q) := (W.question z,W.answer z (f z))

def call : Label B Q x → Call
  | .inl y =>
    ⟨true, W.input (B.next x y), W.result P f (B.next x y),
      ((P.recall x y).requests f).map (W.pair f), P.count f (B.next x y) * fee⟩
  | .inr z => ⟨false, W.question z, W.answer z (f z), [W.pair f z], 0⟩

theorem mapped {k d : ℕ} {code : Block} {s t : Stores (Context k d)}
    {l : List (Label B Q x)} {n : ℕ}
    (h : Eval (W.channel P f x k d) code s t l n) :
    Eval (OrdinaryRAM.channel k d) code s t (l.map (W.call P f x fee)) n :=
  relabel (C := W.channel P f x k d) (D := OrdinaryRAM.channel k d) (W.call P f x fee)
    rfl rfl (fun y => by cases y <;> rfl) (fun y => by cases y <;> rfl) h

theorem log (l : List (Label B Q x)) :
    (l.map (W.call P f x fee)).flatMap Call.log =
      (l.flatMap (requests P f x)).map (W.pair f) := by
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro a _
  cases a <;> rfl

theorem charge (l : List (Label B Q x)) :
    ((l.map (W.call P f x fee)).map Call.cost).sum =
      ((l.filterMap Sum.getLeft?).map (fun y => P.count f (B.next x y))).sum * fee := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a with
    | inl y =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih]
      change _ = (P.count f (B.next x y) + _) * fee
      rw [Nat.add_mul]
      rfl
    | inr z =>
      rw [List.map_cons,List.map_cons,List.sum_cons,ih]
      exact Nat.zero_add _

end Wire

end GI.Quartic.OrdinaryRAM
