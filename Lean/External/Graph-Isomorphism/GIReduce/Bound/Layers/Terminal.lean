module

public import GIReduce.Bound.Layers.Walk

@[expose] public section

/-!
# The remaining projection question

Every terminal quotient has a large normal layer unless it is trivial.
Run the elementary, listing and relative-index shortcuts again on
this new packet. The order of the permutation cover is unchanged.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer

variable {d k N : ℕ} (t : TopQuestion d)

def tryTerminal (N : ℕ) : Option t.Reply :=
  if t.J.order ≤ projectedCap d N then some t.listed
  else match t.quick with
    | some r => some r
    | none => t.scan (projectedCap d N)

def terminalVisits (N : ℕ) := if t.J.order ≤ projectedCap d N then t.visits else 0

theorem tryTerminal_good {r : t.Reply} (h : t.tryTerminal N = some r) : t.Good r := by
  unfold tryTerminal at h
  split at h
  · exact Option.some.inj h ▸ t.listed_good
  split at h
  · exact Option.some.inj h ▸ t.quick_good ‹_›
  exact t.scan_good h

theorem tryTerminal_failed (h : t.tryTerminal N = none) (hs : SmallIndex k N t)
    (he : t.J.cyclicLifts = []) (hn : ¬ t.affordable) :
    BeyondPowers k N t := by
  unfold tryTerminal at h
  split at h
  · contradiction
  rename_i hj
  split at h
  · contradiction
  rename_i hq
  have hu : projectedCap d N < Relative.smaller t.left t.right :=
    Nat.lt_of_not_ge fun hl => by
      have hh := (t.scan_iff _).mpr hl
      rw [h] at hh
      contradiction
  exact ⟨⟨⟨hs,hq,hn⟩,lt_of_not_ge hj,hu⟩,by rw [t.J.empty_index he]; exact lt_of_not_ge hj⟩

theorem terminalVisits_bound (h : t.measure ≤ N) : t.terminalVisits N ≤ (projectedCap d N)^6 := by
  unfold terminalVisits
  split
  · exact t.visits_cap h
  exact Nat.zero_le _

def route (N : ℕ) : t.Route (projectedCap d (N^26)) := Plan.build _ _

abbrev reduced (N : ℕ) := t.terminal (t.route N)

theorem reduced_small (h : BeyondPowers k N t) (he : t.J.cyclicLifts = []) :
    SmallIndex k (N^26) (t.reduced N) :=
  t.segment_small (t.route N).last (t.route N).ascending h.1.1.1 he

theorem reduced_empty : (t.reduced N).J.cyclicLifts = [] := rfl

theorem reduced_failed (h : BeyondPowers k N t) (he : t.J.cyclicLifts = [])
    (hf : (t.reduced N).tryTerminal (N^26) = none) :
    BeyondPowers k (N^26) (t.reduced N) ∧
      Large (t.reduced N).J.cover.denote (projectedCap d (N^26)) := by
  have hs := t.reduced_small h he
  have hh := (t.reduced N).tryTerminal_failed hf hs t.reduced_empty h.1.1.2.2
  refine ⟨hh,?_⟩
  rcases (t.route N).terminal with ht|hl
  · have hu : (t.reduced N).J.order = 1 := by
      rw [TopBase.order_eq]
      change Nat.card (t.J.cover.group ⧸ (t.route N).last.group) = 1
      rw [← Subgroup.index_eq_card,ht,Subgroup.index_top]
    have hmin := (t.reduced N).min_measure.trans ((t.reduced N).size_cap hs.1)
    have hlt := hh.1.2.1
    omega
  exact hl

end GI.Faithful.TopQuestion
