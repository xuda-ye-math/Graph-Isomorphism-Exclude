module

public import GIReduce.Bound.Ordinary.Enlarge.Restore
public import GIReduce.Bound.Ordinary.Enlarge.Original

@[expose] public section

/-!
# A common-top intersection through two exact ordinary restorations

The first and last fees account for building the common-top
expansion and lifting back to the original source. An independent
fee is charged at each of the two possible restorations.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} {x : Presented d m s k n G Q}
    (A B : x.Side)

open GI.Bound GI.Faithful.Ordinary

variable (u : Perm n) {j : Internal d} {F : Frame j} {a : ℕ} {c : Rules} {r : Tables.Rates}
    {p : Monomial} (T : Tables.Reduction r d)
    (H : (A.diagonal B).Limits F c r p a) (fee : ℕ)
    (resolve : ∀ q : A.Ticket B, Query (fun y : F.Request c => y.val.Reply) q.Reply)
    (f : ∀ y : F.Request c, y.val.Reply)

def solve : Query (fun y : F.Request c => y.val.Reply) (Answer (G × G)) :=
  .charge fee ((A.expand B u T H).bind fun z =>
    ((A.restore B fee z).substitute resolve).bind fun w =>
      .charge fee (.done (A.recover B w)))

def initial := (A.expand B u T H).run f

def simulate (q : A.Ticket B) := (resolve q).run f

def visits := (A.restore B fee (A.initial B u T H f)).requests (A.simulate B resolve f)

theorem solve_run :
    (A.solve B u T H fee resolve).run f =
      A.recover B ((A.restore B fee (A.initial B u T H f)).run (A.simulate B resolve f)) := by
  simp only [solve,Query.run,Query.run_bind,Query.run_substitute]
  rfl

theorem solve_requests :
    (A.solve B u T H fee resolve).requests f = (A.expand B u T H).requests f ++
      (A.visits B u T H fee resolve f).flatMap (fun q => (resolve q).requests f) := by
  simp only [solve,Query.requests,Query.requests_bind,Query.requests_substitute,List.append_nil]
  rfl

theorem solve_short : Tables.Compact (m+m) ((A.solve B u T H fee resolve).run f) := by
  rw [A.solve_run]
  exact A.recover_short B _

theorem solve_exact (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (A.solve B u T H fee resolve).requests f, y.val.Good (f y))
    (hr : ∀ q ∈ A.visits B u T H fee resolve f,
      (∀ y ∈ (resolve q).requests f, y.val.Good (f y)) → q.job.Good ((resolve q).run f)) :
    values ((A.solve B u T H fee resolve).run f) = A.target B u := by
  rw [A.solve_requests] at hf
  have he : values (A.initial B u T H f) = A.agreement B u :=
    A.expand_exact B u T H f ht hp (fun y h => hf y (List.mem_append_left _ h))
  rw [A.solve_run]
  apply A.recover_exact B u
  rw [A.restore_exact B fee _ (A.simulate B resolve f) (fun q hq => hr q hq (fun y hy =>
    hf y (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,hy⟩)))),he]
  rfl

end GI.Faithful.Linked.Presented.Side
