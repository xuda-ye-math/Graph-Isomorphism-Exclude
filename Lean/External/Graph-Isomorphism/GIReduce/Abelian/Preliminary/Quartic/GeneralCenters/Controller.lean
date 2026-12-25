module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralCenters.Conditional

@[expose] public section

/-!
# One sixth for matching and one third per ordinary job

The remaining sixth is available to the preliminary top probe.
Guards are established on every transcript. A bad earlier reply
does not affect the prices of the two ordinary visits.
-/

noncomputable section

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u i

abbrev Step (H : Type) := Stage H H (H × H)

variable {H : Type}

def price (w : ℕ) : Step H → ℕ
  | .matching _ => w / 6
  | .ordinary _ | .centers _ => w / 3

def reserve (w : ℕ) := w / 6 + w / 3 + w / 3

theorem reserve_le (w : ℕ) : w / 6 + reserve w ≤ w := by
  unfold reserve
  omega

theorem price_le (w : ℕ) (s : Step H) : price w s ≤ w := by
  cases s <;> exact Nat.div_le_self _ _

theorem schedule_le (w : ℕ) {l : List (Step H)} (s : Stage.Schedule l) :
    (l.map (price w)).sum ≤ reserve w := by
  cases s <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,price,reserve] <;>
    omega

private theorem flatten {J : Type*} {w : ℕ} {l : List (Step H)}
    (r : Step H → List J) (v : Step H → ℕ) (c : J → ℕ) (s : Stage.Schedule l)
    (h : ∀ i ∈ l, v i ≤ price w i + ((r i).map c).sum) :
    (l.map v).sum ≤ reserve w + ((l.flatMap r).map c).sum := by
  refine le_trans ?_ (Nat.add_le_add_right (schedule_le w s) _)
  clear s
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons]
    have head := h i List.mem_cons_self
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

variable {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,i,0}} {x : B.Node}
    (go : B.Calls (fun z : R.Request c => z.val.Reply) x)
    (p : Query (@Stage.Reply H H (H × H)) (Tables.Answer H))
    (good : ∀ s : Step H, s.Reply → Prop)
    (a work calls : ℕ)

structure Controller where
  guard : Step H → Prop
  piece : ∀ s : Step H, Branch.Fragment go s.Reply (good s) (guard s)
    (s.pairedCharge a) 0 (price work s) (price calls s)
  inside : ∀ g, ∀ s ∈ p.requests g, guard s

namespace Controller

variable {go p good a work calls} (t : Controller go p good a work calls)
    (f : R.ShortAnswers c)

def relax : PairedController go p good a work calls where
  guard := t.guard
  piece s := (t.piece s).price (price_le _ _) (price_le _ _)
  inside _ := t.inside _

theorem work_bound (s : Stage.Schedule (p.requests (t.relax.service f))) :
    t.relax.body.localCost f ≤ p.localCost (t.relax.service f) + reserve work +
      ((t.relax.visits f).map (fun y => (go y).localCost f)).sum := by
  rw [PairedController.body,Query.localCost_substitute,Nat.add_assoc]
  exact Nat.add_le_add_left (flatten (fun i => (t.piece i).visits f)
    (fun i => (t.piece i).body.localCost f) _ s
    (fun i hi => (t.piece i).localCost f (t.inside _ _ hi))) _

theorem calls_bound (s : Stage.Schedule (p.requests (t.relax.service f))) :
    (t.relax.body.requests f).length ≤ reserve calls +
      ((t.relax.visits f).map (fun y => ((go y).requests f).length)).sum := by
  rw [PairedController.body,Query.requests_substitute,List.length_flatMap]
  exact flatten (fun i => (t.piece i).visits f)
    (fun i => ((t.piece i).body.requests f).length) _ s
    (fun i hi => (t.piece i).requests f (t.inside _ _ hi))

end Controller

end GI.Abelian.Preliminary.GeneralCenters
