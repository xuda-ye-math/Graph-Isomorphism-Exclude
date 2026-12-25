module

public import GIReduce.Bound.LogSquared.Wide.CutCost

@[expose] public section

/-!
# Fresh whole-frame dialogue on the intermediate cover
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G H : Type} [Group G] [Group H] {d D s q : ℕ}
open GI.Bound GI.Faithful.Ordinary
variable {w e : ℕ} {c : Rules} {j : Internal d} {F : Frame j}
variable {a b m u i l : ℕ}

variable (A : Solver c d w) (hd : 5 ≤ d) (e : ℕ)
    (S : Project (width d w) c.index) (hs : S.Correct)
    (j : Internal d) (f : ∀ y, Quartic.ProposedReply (params c w e) j y)
    (z : Packet (whole j) c w)

abbrev propose (x : AtDegree d z.val.squareDegree) : Quartic.Second (params c w e) j :=
  ⟨x.val,by
    rw [x.property]
    exact (whole_shape z e).trans (Nat.mul_le_mul_left _
      ((params c w e).domains.domain.monotone (Quartic.degree_le_request hd) le_rfl))⟩

def localStep : Query (Quartic.ProposedReply (params c w e) j) z.val.Reply :=
  Query.reindex (Reply := Quartic.ProposedReply (params c w e) j) (propose hd e j z)
    (resolve z.val z.property.classOK S hs e (projection_allowed z))

theorem local_good (hf : ∀ y ∈ (localStep hd e S hs j z).requests f, y.val.Good (f y)) :
    z.val.Good ((localStep hd e S hs j z).run f) := by
  rw [localStep,Query.reindex_requests] at hf
  rw [localStep,Query.reindex_run]
  apply sound
  intro y hy
  exact hf _ (List.mem_map.mpr ⟨y,hy,rfl⟩)

theorem local_price (hp : S.Priced i l) :
    (localStep hd e S hs j z).localCost f ≤
      LogSquaredBudget (Exact.projA c (i*(w+1+2)^2) l e) (Exact.projB c l e) j.measure d := by
  rw [localStep,Query.reindex_cost]
  exact (price z.val z.property.classOK S hs e (projection_allowed z) _
    hp (le_refl (width d w) : width d w ≤ (d+2)^(w+1)) (le_max_right _ _)).trans
      (nested (local_bound z))

def round : Query (Quartic.ProposedReply (params c w e) j) j.Reply :=
  (A.expand j (whole j) (whole_exact j)).substitute (localStep hd e S hs j)

theorem round_good (ha : Correct A)
    (hf : ∀ y ∈ (round A hd e S hs j).requests f, y.val.Good (f y)) :
    j.Good ((round A hd e S hs j).run f) := by
  rw [round,Query.requests_substitute] at hf
  rw [round,Query.run_substitute]
  apply ha
  intro x hx
  exact local_good hd e S hs j f x fun y hy => hf _ (List.mem_flatMap.mpr ⟨x,hx,hy⟩)

end GI.LogSquared.Wide
