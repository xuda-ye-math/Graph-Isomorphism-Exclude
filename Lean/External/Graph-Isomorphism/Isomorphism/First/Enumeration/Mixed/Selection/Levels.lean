module

public import Isomorphism.First.Enumeration.Mixed.Selection.Input

@[expose] public section

/-!
# The ordered layers of one orbit, with empty terminal padding
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector

open Formula Image Mixed.Cover GI.Selection GI.Tables GI.Position.Equalizer
open GI.RAM.First.Quartic.LabelScheme GI.Faithful

namespace World

structure Level (u : World) where
  n : ℕ
  action : RightAction u.G (Fin n)
  names : Labels u.ρ action
  positive : 1 ≤ n
  transitive : action.Transitive
  bounded : n ≤ u.B.n

namespace Level

variable {u : World} (a : u.Level) (h : 2 ≤ a.n)

abbrev m := BlockIndex.count (Least.relation a.action u.gens h)
abbrev upper := Least.action a.action u.gens u.generated h
abbrev parent := Least.layer a.action u.gens u.generated h

def next : u.Level where
  n := a.m h
  action := a.upper h
  names := a.names.above (a.parent h)
  positive := Least.positive a.action u.gens h
  transitive := Least.transitive a.action u.gens u.generated h a.transitive
  bounded := (a.parent h).parent_count.trans a.bounded

def advance := if ha : 2 ≤ a.n then a.next ha else a

def here := if ha : 2 ≤ a.n then a.names.parents (a.parent ha) else []

def sites := (flatten u.hd u.sizes a.names
  (Hierarchy.build u.gens u.generated a.action a.positive a.transitive) a.bounded).sites

include h in
theorem step : a.sites = a.names.parents (a.parent h) ++ (a.next h).sites := by
  rcases a with ⟨n,s,t,hp,ht,hb⟩
  change 2 ≤ n at h
  match n with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    unfold sites
    rw [Hierarchy.build,flatten]
    rfl

theorem last (e : ¬2 ≤ a.n) : a.sites = [] := by
  rcases a with ⟨n,s,t,hp,ht,hb⟩
  change ¬2 ≤ n at e
  obtain rfl : n = 1 := by omega
  unfold sites
  rw [Hierarchy.build,flatten]
  rfl

theorem relation : a.sites = a.here ++ a.advance.sites := by
  by_cases he : 2 ≤ a.n
  · rw [here,advance,dite_eq_left he,dite_eq_left he,a.step he]
  rw [here,advance,dite_eq_right he,dite_eq_right he,List.nil_append]

theorem padded (k : ℕ) (hk : a.n ≤ k+1) : a.sites =
    (List.finRange k).flatMap (fun j => (advance^[j.val] a).here) := by
  induction k generalizing a with
  | zero =>
    rw [a.last (by omega)]
    rfl
  | succ k ih =>
    have ht : a.advance.n ≤ k+1 := by
      unfold advance
      split
      · rename_i e
        have hm : (a.next e).n < a.n := Least.decrease a.action u.gens e
        omega
      omega
    rw [a.relation,ih a.advance ht,List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    rfl

theorem scan_eq : a.sites.flatMap u.scan =
    (List.finRange u.B.n).flatMap (fun j => (advance^[j.val] a).here.flatMap u.scan) := by
  rw [a.padded u.B.n (a.bounded.trans (Nat.le_succ _)),List.flatMap_assoc]

end Level
end World

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Selector
