module

public import Isomorphism.First.Quartic.Ordinary.Regular.Exit
public import Isomorphism.First.Quartic.Ordinary.Regular.Controller

@[expose] public section

/-!
# Two restoration calls on the ordinary channel

The initial comparison runs with a saved copy of the input. A restoration
either returns the empty answer immediately or issues one ordinary call.
Its decoder receives the whole correlated answer, before projection, as
well as the result of the call. Each block restores the arbitrary suffix
saved by the enclosing structural dialogue.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.OrdinaryControl GI.Tasks GI.Quartic.Large.Replay
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Batch Eval)

structure Pass where
  probe : Program
  pull : Program

def capture (k : ℕ) (p : Block) : Block :=
  .seq (.basic (archive (34+k))) (.seq p (.basic (advance (34+k))))

def Pass.code (s : Pass) (k : ℕ) (exit : Block) : Block :=
  .seq (.basic (archive (34+k))) (.seq (.basic s.probe)
    (choose (.basic (release (34+k)))
      (.seq exit (.seq (.basic (advance (34+k))) (.basic s.pull)))))

def Local (k d : ℕ) (p : Program) (u v : Bits) (bound : ℕ) : Prop :=
  ∀ w, Batch p (held (k := k) (d := d) u w) (held v w) bound

def space (limit bound : ℕ) := 2*bound + 2 + limit

private theorem fits {u w : Bits} {bound limit : ℕ}
    (hu : u.length ≤ bound) (hw : w.length ≤ limit) :
    (record u w).length ≤ space limit bound := by
  rw [record_length,space]
  omega

universe a b

variable {B : Branch.{a,b,0}} {Q : Type} {R : Q → Type}
    {W : Wire B R} {P : B.Program R} {f : ∀ z, R z} {x : B.Node} {k d : ℕ}
    {p q : Block} {u v z : Bits} {l l' : List (B.Child x)} {r r' : List Q}
    {limit fee cost bound : ℕ}

theorem sequence (h : Run W P f x k d p u v l r limit fee)
    (g : Run W P f x k d q v z l' r' limit cost) :
    Run W P f x k d (.seq p q) u z (l ++ l') (r ++ r') limit (1+fee+cost) := by
  obtain ⟨a,ha,hr,run⟩ := h
  obtain ⟨b,hb,hs,exec⟩ := g
  refine ⟨a ++ b,by rw [List.filterMap_append,ha,hb],by rw [List.flatMap_append,hr,hs],?_⟩
  intro w hw
  obtain ⟨_,e,he⟩ := run w hw
  obtain ⟨_,t,ht⟩ := exec w hw
  exact ⟨_,e.seq t,by omega⟩

theorem decode {a : Program} (h : Run W P f x k d p u v l r limit fee)
    (g : Local k d a v z cost) :
    Run W P f x k d (.seq p (.basic a)) u z l r limit (1+fee+cost) := by
  have z' : Run W P f x k d (.basic a) v z [] [] limit cost :=
    ⟨[],rfl,rfl,fun w _ => ⟨_,.basic (g w) (held_clean rfl _ _),le_rfl⟩⟩
  simpa only [List.append_nil] using sequence h z'

theorem captured (hu : u.length ≤ bound) (hv : v.length ≤ bound)
    (h : Run W P f x k d p u v l r (space limit u.length) bound) :
    Run W P f x k d (capture k p) u (record v u) l r limit (58+94*bound) := by
  obtain ⟨a,ha,hr,run⟩ := h
  refine ⟨a,ha,hr,fun w hw => ?_⟩
  obtain ⟨_,t,ht⟩ := run _ (fits (u := u) le_rfl hw)
  have e := t.seq (.basic (Exit.advance_run u v w) (held_clean rfl _ _))
  simp only [List.append_nil] at e
  exact ⟨_,(Eval.basic (Exit.archive_run u w) (held_clean rfl _ _)).seq e,by omega⟩

variable (s : Pass)

theorem Pass.empty (hu : u.length ≤ bound)
    (h : Local k d s.probe u (false :: u) bound) :
    Run W P f x k d (s.code k p) u u [] [] limit (64+96*bound) := by
  refine ⟨[],rfl,rfl,fun w _ => ?_⟩
  refine ⟨_,(Eval.basic (Exit.archive_run u w) (held_clean rfl _ _)).seq
    ((Eval.basic (h (record u w)) (held_clean rfl _ _)).seq
      (choose_left rfl (.basic (Exit.release_run u w) (held_clean rfl _ _)))),?_⟩
  omega

theorem Pass.nonempty {result : Bits} (hu : u.length ≤ bound) (hz : z.length ≤ bound)
    (h : Local k d s.probe u (true :: v) bound)
    (g : Run W P f x k d p v z l r (space limit bound) bound)
    (endRun : Local k d s.pull (record z u) result bound) :
    Run W P f x k d (s.code k p) u result l r limit (64+96*bound) := by
  obtain ⟨a,ha,hr,run⟩ := g
  refine ⟨a,ha,hr,fun w hw => ?_⟩
  obtain ⟨_,t,ht⟩ := run _ (fits hu hw)
  have e := t.seq ((Eval.basic (Exit.advance_run u z w) (held_clean rfl _ _)).seq
    (.basic (endRun w) (held_clean rfl _ _)))
  simp only [List.append_nil] at e
  refine ⟨_,(Eval.basic (Exit.archive_run u w) (held_clean rfl _ _)).seq
    ((Eval.basic (h (record u w)) (held_clean rfl _ _)).seq (choose_right rfl e)),?_⟩
  omega

end GI.Quartic.OrdinaryRAM.Regular.Comparison
