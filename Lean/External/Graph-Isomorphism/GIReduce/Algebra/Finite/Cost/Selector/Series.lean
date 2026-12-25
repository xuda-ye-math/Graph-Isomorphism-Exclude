module

public import GIReduce.Algebra.Finite.Cost.Selector.Centralizer
public import GIReduce.Algebra.Finite.Cost.Permutation.Monotone

@[expose] public section

/-!
# Charging the derived-series scan on a restricted permutation domain

The implementation tests each searched term independently. This
includes the cost of recomputing earlier commutators. The subgroup
and ambient sifts use distinct elementary request tags.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Selector

open PermutationProgram

variable {Q α : Type*} {R : Q → Type*}

def find (f : α → Query R Bool) : List α → Query R (Option α)
  | [] => .done none
  | x::xs => (f x).bind fun hit => if hit then .done (some x) else find f xs

theorem find_spec {f : α → Query R Bool} {g : α → Bool} {σ : ∀ q, R q} {rate : ℕ}
    (l : List α) (h : ∀ x ∈ l, Duplex.Uses σ (f x) (g x) rate) :
    Duplex.Uses σ (find f l) (l.find? g) (l.length*rate) := by
  induction l with
  | nil => exact Duplex.Uses.ret _ _ _
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [find,List.find?_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    refine head.bind ?_
    cases g x
    · exact ih tail
    · exact Duplex.Uses.ret _ _ _

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]
    (N : Frame.{u,v} p P) (a z : List N.G)

abbrev SeriesReply :=
  Duplex.Reply (Reply (G := listGroup z) (X := P)) (Reply (G := N.G) (X := P))

def term (i : ℕ) : Query (SeriesReply N z) (List N.G) :=
  let M := N.restrict z
  (Duplex.left (derived M.points M.gens i)).bind fun s =>
    .done (s.map (listGroup z).subtype)

def contained (i : ℕ) : Query (SeriesReply N z) Bool :=
  (term N z i).bind fun l => Duplex.right (every (member N.points a) l)

def last (m : ℕ) : Query (SeriesReply N z) ℕ :=
  (find (contained N a z) (List.range (m+1))).bind fun t => .done (t.getD 0)

def layer : Query (SeriesReply N z) (List N.G) :=
  (last N a z (Fintype.card P * Fintype.card P)).bind fun k =>
  (term N z (k-1)).bind fun t =>
    Duplex.right (compress N.points (a ++ t))

def termUnits (d b : ℕ) := derivedUnits d b (d*d) (d*d)
def testUnits (d b : ℕ) := termUnits d b + (d*d)*memberUnits d b (d*d)
def layerUnits (d b : ℕ) :=
  (d*d+1)*testUnits d b + (termUnits d b + (d*d+d*d)*compressionRate d b)

variable [DecidableEq P]

def seriesService : ∀ q, SeriesReply N z q :=
  Duplex.service (service (N.restrict z).π) (service N.π)

theorem derived_length (i : ℕ) :
    (N.derived z i).length ≤ Fintype.card P * Fintype.card P := by
  let M := N.restrict z
  erw [Frame.derived,List.length_map]
  simpa only [Nat.card_eq_fintype_card] using!
    NormalList.derived_length M.π M.points M.gens M.faithful M.full i

variable {N} {c : Capacity P} {h : ℕ} (e : Fits c N h)
    (ha : a.length ≤ Fintype.card P * Fintype.card P)
    (hz : z.length ≤ Fintype.card P * Fintype.card P)

include e hz in
theorem term_spec (i : ℕ) (hi : i ≤ Fintype.card P * Fintype.card P) :
    Duplex.Uses (seriesService N z) (term N z i) (N.derived z i)
      (termUnits (Fintype.card P) c.b) := by
  let M := N.restrict z
  have hl : M.gens.length ≤ Fintype.card P * Fintype.card P := by
    simpa only [M,Frame.restrict,Transport.asMembers,List.length_map,List.length_attach] using hz
  have ht := derived_spec M.π M.faithful M.points M.full e.points M.gens hl i
  exact ((ht.uses.left (service N.π)).thenRet (List.map (listGroup z).subtype)).relax
    (derivedUnits_mono le_rfl le_rfl le_rfl hi)

include e ha hz in
theorem contained_spec (i : ℕ) (hi : i ≤ Fintype.card P * Fintype.card P) :
    Duplex.Uses (seriesService N z) (contained N a z i) (N.contains a (N.derived z i))
      (testUnits (Fintype.card P) c.b) := by
  refine (term_spec z e hz i hi).bind ?_
  exact (contains_spec N.π N.points a _ e.points ha (derived_length N z i)).uses.right _

include e ha hz in
theorem last_spec :
    let d := Fintype.card P
    Duplex.Uses (seriesService N z) (last N a z (d*d)) (N.last a z (d*d))
      ((d*d+1)*testUnits d c.b) := by
  intro d
  have ht := find_spec (List.range (d*d+1)) (fun i hi =>
    contained_spec a z e ha hz i (Nat.le_of_lt_succ (List.mem_range.mp hi)))
  rw [List.length_range] at ht
  exact ht.thenRet (·.getD 0)

omit e ha hz in
theorem last_le (m : ℕ) : N.last a z m ≤ m := by
  unfold Frame.last
  cases h : (List.range (m+1)).find? (fun i => N.contains a (N.derived z i)) with
  | none => exact Nat.zero_le _
  | some i => exact Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some h))

include e ha hz in
theorem layer_spec :
    Duplex.Uses (seriesService N z) (layer N a z) (N.layerRows a z)
      (layerUnits (Fintype.card P) c.b) := by
  refine (last_spec a z e ha hz).bind ?_
  refine (term_spec z e hz _ ((Nat.sub_le _ _).trans (last_le a z _))).bind ?_
  refine ((compress_spec N.π N.faithful N.points N.full e.points _).uses.right _).relax
    (Nat.mul_le_mul_right _ ?_)
  rw [List.length_append]
  exact Nat.add_le_add ha (derived_length N z _)

end GI.FiniteAlgebra.Dispatch.Cost.Selector
