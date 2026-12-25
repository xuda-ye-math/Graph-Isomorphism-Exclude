module

public import GIReduce.Table.Quartic.Pairs
public import GIReduce.Table.Quartic.Copies
public import GIReduce.Table.Label.Run

@[expose] public section

/-!
# Traces of listed label plans

The terminal algorithm checks each listed permutation by conjunction.
Its subset recurrence concerns only the table of cluster pairs. Both
steps use single intersections on the original group.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful GI.Tables.Label

variable {G H I J : Type} [Group G] [Group H] {d s n m : ℕ}
    {R : Numbered d s G} {M K : Subgroup H}

def AllListed (d : ℕ) : {M K : Subgroup H} → Scheme H M K → Prop
  | _, _, .point p => ListedLayer p.layer d
  | _, _, .group _ _ lo hi => AllListed d lo ∧ AllListed d hi
  | _, _, .refine _ child => AllListed d child

namespace OnlyPairs

variable (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)

theorem frontier (c : Cells H m) : OnlyPairs (Frontier.solve S r t hd c) := by
  have h : ∀ l, OnlyPairs (Frontier.loop S r t hd c l) := by
    intro l
    induction l with
    | nil => exact done _
    | cons x xs ih =>
      refine bind ih fun z => fill fun Y => ?_
      unfold Frontier.entry
      refine gather fun y => ?_
      unfold Frontier.trial
      split
      · exact impose _ _ _ _ _
      exact done _
  exact charge (bind (h _) fun _ => done _)

theorem local_match (p : Point M K) (hp : ListedLayer p.layer d)
    (c : Cells H p.size) (a : Fin p.clusters) (g : H) :
    OnlyPairs (p.localMatch S r t hd c a g) := by
  rw [local_listed S r t hd p hp]
  exact charge (gather fun _ => impose _ _ _ _ _)

theorem clusters (p : Point M K) (hp : ListedLayer p.layer d) (c : Cells H p.size) :
    OnlyPairs (p.clusterTable S r t hd c) := by
  refine matrix fun a b => ?_
  unfold Point.pair
  apply charge
  split
  · exact done _
  exact local_match S r t hd p hp _ _ _

theorem point (p : Point M K) (hp : ListedLayer p.layer d)
    (L : Side H I) (B : Side H J) (c : Label.Grid H I J) :
    OnlyPairs (p.solve S r t hd L B c) :=
  charge (bind (clusters S r t hd p hp _) (frontier S r t hd))

variable [DecidableEq I] [DecidableEq J]

omit [Group H] in
theorem tabulate {r : Rates} {t : Tables.Input G} {L : Side H I} {B : Side H J} {call : I → J → Cmd R r t (Answer H)}
    (h : ∀ i j, OnlyPairs (call i j)) : OnlyPairs (Label.tabulate L B call) :=
  bind (fill fun ij => h ij.1 ij.2) fun _ => done _

theorem plan (D : Scheme H M K) (h : AllListed d D)
    (L : Side H I) (B : Side H J) (c : Label.Grid H I J) :
    OnlyPairs (D.run S r t hd L B c) := by
  induction D generalizing I J with
  | point p => exact point S r t hd p h _ _ _
  | group n _ lo hi il ih =>
    rw [AllListed] at h
    rw [Scheme.run]
    unfold groupStep
    exact charge (bind (tabulate fun _ _ => il h.1 _ _ _) fun _ => ih h.2 _ _ _)
  | refine e child ih =>
    let := S.base.injective.decidableEq
    rw [AllListed] at h
    rw [Scheme.run]
    dsimp only [refineStep]
    apply charge
    split
    · exact done _
    refine bind (tabulate fun _ _ => impose _ _ _ _ _) fun grid => ?_
    exact gather fun _ => ih h _ _ grid

end OnlyPairs
end GI.Tables.Fixed.Quartic
