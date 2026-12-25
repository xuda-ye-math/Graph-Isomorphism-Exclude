module

public import GIReduce.Bound.LogSquared.Wide.Domains

@[expose] public section

/-!
# Applying a wide dialogue after the terminal cut

The dialogue sees the exact kernel and the split frame. Both its output
and every reached reply retain the complete preimages.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}
open GI.Bound GI.Faithful.Ordinary
variable {w e : ℕ} {c : Rules} {j : Internal d} {F : Frame j}
variable {a b m u i l : ℕ}

structure Solver (c : Rules) (d w : ℕ) where
  expand (j : Internal d) (F : Frame j) :
    F.Exact → Query (fun z : Packet F c w => z.val.Reply) j.Reply

variable (A : Solver c d w)

def Correct : Prop :=
  ∀ (j : Internal d) (F : Frame j) (he : F.Exact) (f : ∀ z : Packet F c w, z.val.Reply),
    (∀ z ∈ (A.expand j F he).requests f, z.val.Good (f z)) →
      j.Good ((A.expand j F he).run f)

structure Priced (a b m u : ℕ) : Prop where
  trace (j : Internal d) (hj : j.Compact) (F : Frame j) (he : F.Exact)
      (f : ∀ z : Packet F c w, z.val.Reply) :
    (A.expand j F he).localCost f ≤ LogSquaredBudget a b j.measure d ∧
    ((A.expand j F he).requests f).length ≤ (d+2+j.degree)^m ∧
    ∀ z ∈ (A.expand j F he).requests f, d+2+z.val.sourceDegree ≤ (d+2+j.degree)^u

variable (hd : 5 ≤ d) (e : ℕ) {x : Faithful.Input d} (t : Terminal x cutMonomial)
    (ht : Sharp t) (hs : 1 ≤ x.degree)

def asFirst (z : Packet t.frame c w) : Quartic.First (params c w e) x :=
  let h := cut_shape t e ht hs z
  ⟨first z.val z.property.classOK,
    h.1.trans ((params c w e).domains.length.monotone (Quartic.original_threshold hd) le_rfl),
    h.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((params c w e).domains.order.monotone (Quartic.degree_le_request hd) le_rfl) _))⟩

def convert (z : Packet t.frame c w) :
    Query (fun j : Quartic.First (params c w e) x => j.val.Reply) z.val.Reply :=
  .charge (z.val.measure^(16+e)) <|
    .ask (asFirst hd e t ht hs z) fun v => .done (read z.val z.property.classOK v)

def perform : Query (fun j : Quartic.First (params c w e) x => j.val.Reply) x.Reply :=
  .charge (t.conversionFee e) <|
    ((A.expand _ t.frame (cut_exact t)).substitute (convert hd e t ht hs)).bind
      fun z => .done (t.recover z)

variable (f : ∀ j : Quartic.First (params c w e) x, j.val.Reply)

theorem requests :
    (perform A hd e t ht hs).requests f =
      ((A.expand _ t.frame (cut_exact t)).requests
        (Query.induced (convert hd e t ht hs) f)).map (asFirst hd e t ht hs) := by
  simp only [perform,Query.requests,Query.requests_bind,List.append_nil,
    Query.requests_substitute,convert,← List.map_eq_flatMap]

theorem perform_good (ha : Correct A)
    (hf : ∀ j ∈ (perform A hd e t ht hs).requests f, j.val.Good (f j)) :
    x.Good ((perform A hd e t ht hs).run f) := by
  rw [requests] at hf
  simp only [perform,Query.run,Query.run_bind,Query.run_substitute]
  apply t.recover_good
  apply ha
  intro z hz
  exact read_good z.val z.property.classOK _
    (hf (asFirst hd e t ht hs z) (List.mem_map.mpr ⟨z,hz,rfl⟩))

end GI.LogSquared.Wide
