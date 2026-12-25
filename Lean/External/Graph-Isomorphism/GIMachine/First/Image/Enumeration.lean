module

public import GIMachine.First.Image.Saturation
public import GIMachine.First.Scan.Search
public import GIReduce.Table.Fixed.Split.Quotient

@[expose] public section

/-!
# Capped enumeration above the trivial subgroup

At the bottom of the series, cosets agree exactly when the original
permutations agree. The paired search with duplicated images therefore
produces the ordered representatives used by the exhaustive splitter.
An absent list certifies that the threshold was exceeded.
-/

namespace GI.RAM.First.Image

open Tables.Fixed
open GI.Faithful (Perm)

variable {d k : ℕ} {x : ImageTask d k} (U : Node x)

theorem action_eq (g t : x.P) :
    (Tables.Image.action (RightAction.ofPerm x.P.subtype)).act 1 g =
      (Tables.Image.action (RightAction.ofPerm x.P.subtype)).act 1 t ↔
    (Transversal.right (Node.bot x).group).act 1 g =
      (Transversal.right (Node.bot x).group).act 1 t := by
  rw [Scan.image_eq,RightAction.toPerm_ofPerm,x.P.subtype_injective.eq_iff,
    Transversal.right_one,Transversal.right_one]
  constructor
  · rintro rfl; rfl
  · intro h
    have hm : g / t ∈ (⊥ : Subgroup x.P) := QuotientGroup.eq_iff_div_mem.mp h
    exact div_eq_one.mp (Subgroup.mem_bot.mp hm)

theorem list_at_bottom (h : (Node.bot x).group ≤ U.group) (cap : ℕ) :
    Tables.Image.list (RightAction.ofPerm x.P.subtype) U.gens cap =
    if (Node.bot x).width U ≤ cap then some ((Node.bot x).enumerate U h).reps else none := by
  let B := Node.bot x
  let ρ := Tables.Image.action (RightAction.ofPerm x.P.subtype)
  let := B.membership
  have same (i : ℕ) : Sift.stages ρ 1 U.gens i = Transversal.list B.group U.gens i :=
    same_stages ρ 1 (Transversal.right B.group) 1 action_eq U.gens i
  have hb (i : ℕ) : (Sift.stages ρ 1 U.gens i).length ≤ B.width U := by
    rw [same,B.width_exact U h]
    exact Transversal.list_length U.gens U.generated i
  have he : Sift.stages ρ 1 U.gens (B.width U) = (B.enumerate U h).reps :=
    same (B.width U)
  have hn := (congrArg List.length he).trans (B.count U h)
  rw [Tables.Image.list,representatives_eq ρ 1 U.gens hb hn cap,he]

def doubles {n : ℕ} (s : List (Perm n)) : List (Scan.Pair n n) := s.map (fun g => (g,g))

theorem double_map (l : List x.P) :
    l.map (x.P.subtype.prod (RightAction.ofPerm x.P.subtype).toPerm) =
      doubles (l.map x.P.subtype) := by
  rw [doubles,List.map_map,RightAction.toPerm_ofPerm]
  rfl

def scan (cap : ℕ) := Scan.state (doubles (U.gens.map x.P.subtype)) cap cap

theorem scan_eq (h : (Node.bot x).group ≤ U.group) (cap : ℕ) :
    scan U cap = if (Node.bot x).width U ≤ cap then
      some (doubles (((Node.bot x).enumerate U h).reps.map x.P.subtype)) else none := by
  rw [scan, ← double_map,Scan.state_eq,list_at_bottom U h]
  split
  · rw [Option.map_some,double_map]
  · rfl

end GI.RAM.First.Image
