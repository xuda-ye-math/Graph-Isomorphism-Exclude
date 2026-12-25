module

public import GIReduce.Bound.LogSquared.Wide.Port
public import GIReduce.Bound.LogSquared.Wide.Fragment

@[expose] public section

/-!
# Degree restriction on a whole table trace

Test only the transmitted degree. When a table bound holds on every
trace the negative branch cannot be visited. No promise about the
answers or decidability of compactness is used in the test.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary
variable {d w u N : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

namespace Gate

abbrev Cap (j : Internal d) (N u : ℕ) :=
  j.Compact → d+2+N^3 ≤ (d+2+j.degree)^u

variable (h : Cap j N u) (z : Packet F c w) (f : Inputs F c w u)

def issue : Dialogue F c w u z.val.Reply :=
  if hz : z.val.sourceDegree ≤ N^3 then
    .ask ⟨z,fun hj => (Nat.add_le_add_left hz _).trans (h hj)⟩ .done
  else .done none

theorem one (hz : z.val.sourceDegree ≤ N^3) :
    ((issue h z).requests f).length = 1 := by
  rw [issue,dite_eq_left hz]
  rfl

theorem sound (hz : z.val.sourceDegree ≤ N^3) (ok : Checks f (issue h z)) :
    z.val.Good ((issue h z).run f) := by
  rw [issue,dite_eq_left hz] at ok ⊢
  exact ok _ List.mem_cons_self

theorem free : (issue h z).localCost f = 0 := by
  unfold issue
  split <;> rfl

variable {α : Type} (Q : Query (fun z : Packet F c w => z.val.Reply) α)

def send : Dialogue F c w u α := Q.substitute (issue h)

def replies : ∀ z : Packet F c w, z.val.Reply := Query.induced (issue h) f

theorem run : (send h Q).run f = Q.run (replies h f) := Query.run_substitute _ _ _

theorem cost : (send h Q).localCost f = Q.localCost (replies h f) := by
  rw [send,Query.localCost_substitute]
  simp [free,replies]

theorem trace (b s r : ℕ) (hb : Star.Budget (I := channel F c w N) b s r (replies h f) Q) :
    ((send h Q).requests f).length ≤ r ∧ (Checks f (send h Q) → Star.Valid (I := channel F c w N) (replies h f) Q) := by
  change (Q.requests (replies h f)).length ≤ r ∧
    (∀ z ∈ Q.requests (replies h f), z.val.sourceDegree ≤ N^3) at hb
  unfold Checks send
  rw [Query.requests_substitute]
  constructor
  · apply le_trans _ hb.1
    rw [List.length_flatMap]
    change ((Q.requests (replies h f)).map _).sum ≤ _
    apply le_of_eq
    rw [List.map_congr_left (l := Q.requests (replies h f)) (g := fun _ => 1) (fun i hi => one h i f (hb.2 i hi))]
    simp
  intro ok i hi
  exact sound h i f (hb.2 i hi) (fun k hk => ok k (List.mem_flatMap.mpr ⟨i,hi,hk⟩))

end Gate
end GI.LogSquared.Wide
end
