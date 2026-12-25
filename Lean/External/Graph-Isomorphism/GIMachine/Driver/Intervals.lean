module

public import GIMachine.Driver.Loop
public import GIReduce.Bound.Intersection.Driver

@[expose] public section

/-!
# Local intervals of an adaptive query

At an ask node the local body must emit the exact child request and
save its continuation above the entire previous suffix. It then stops.
The subsequent interval starts with the externally supplied reply and
the saved word. No local premise executes a child subtree.
-/

namespace GI.RAM.Driver

universe u v

structure Wire {Q : Type u} (Reply : Q → Type v) where
  request : Q → Bits
  response : ∀ x, Reply x → Bits

variable {Q : Type u} {L : Faithful.Layout Q} {Reply : Q → Type v}

inductive Intervals (R : Registers) (B : Code) (ready : State → Prop) (wire : Wire Reply)
    (x : Q) (f : ∀ y : L.Child x, Reply y.val) :
    Query (fun y : L.Child x => Reply y.val) (Reply x) → Entry → ℕ → Prop where
  | done {e : Entry} {a : Reply x} {n : ℕ}
      (emit : ∀ s, ready s → s.reg R.mode = [] → ∀ tail,
        RunsTo (e.body B) (e.input R s tail)
          (R.returned s (wire.response x a) tail) n) :
      Intervals R B ready wire x f (.done a) e (e.ticks+n)
  | charge {e : Entry} {q n} (w : ℕ) (next : Intervals R B ready wire x f q e n) :
      Intervals R B ready wire x f (.charge w q) e n
  | ask {e : Entry} {y : L.Child x}
      {k : Reply y.val → Query (fun z : L.Child x => Reply z.val) (Reply x)}
      {saved : Bits} {n m : ℕ}
      (emit : ∀ s, ready s → s.reg R.mode = [] → ∀ tail,
        RunsTo (e.body B) (e.input R s tail)
          (R.start s (wire.request y.val) (true :: (frame saved ++ tail))) n)
      (next : Intervals R B ready wire x f (k (f y))
        (.resume (wire.response y.val (f y)) saved) m) :
      Intervals R B ready wire x f (.ask y k) e (e.ticks+n+m)

variable {R : Registers} {B : Code} {ready : State → Prop} {wire : Wire Reply} {x : Q}
    {f : ∀ y : L.Child x, Reply y.val} {p : Query (fun y : L.Child x => Reply y.val) (Reply x)}
    {e : Entry} {n : ℕ}

/-- Each recursive assumption is used once for each occurrence of a request.
The saved word is private to that caller and arbitrary suffixes are retained. -/
theorem Intervals.graft (hp : Intervals R B ready wire x f p e n)
    (s : State) (hs : ready s) (hm : s.reg R.mode = []) (tail : Bits)
    (bound : L.Child x → ℕ)
    (children : ∀ y ∈ p.requests f, ∀ suffix,
      Segment R B (R.start s (wire.request y.val) suffix)
        (R.returned s (wire.response y.val (f y)) suffix) (bound y)) :
    Segment R B (e.active R s tail) (R.returned s (wire.response x (p.run f)) tail)
      (n + ((p.requests f).map bound).sum) := by
  induction hp with
  | done emit =>
    rw [Query.requests, List.map_nil, List.sum_nil, Nat.add_zero]
    exact Segment.local_run hm _ _ (emit s hs hm tail)
  | charge _ _ ih => exact ih children
  | @ask e y k saved n m emit next ih =>
    rw [Query.requests] at children
    have child := children y (List.mem_cons_self ..) (true :: (frame saved ++ tail))
    have before := Segment.local_run hm e tail (emit s hs hm tail)
    have after := ih (fun z hz => children z (List.mem_cons_of_mem _ hz))
    rw [Query.requests, List.map_cons, List.sum_cons]
    exact ((before.trans child).trans after).mono (by omega)

end GI.RAM.Driver
