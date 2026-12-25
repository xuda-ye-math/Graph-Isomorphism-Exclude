module

public import GIReduce.LogSquared.Positions.PrefixCell

@[expose] public section

/-!
# Computing each level once and returning a finite lookup table
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

variable (P : Check A K)

open GI.Tables.Subset Coupling

variable (D : Data A K) (N : ℕ) (hd : Correct A f P D N)
    (service : ∀ p : Pair (G × K), p.Reply)

variable {n : ℕ} {c : Cache A K}
  (hs : 0 < n → Good A f P D N (n-1) c)
  {x : A.Frame} (hx : A.length x + n ≤ N)

variable [DecidableEq A.Frame] [DecidableEq G]

def keys (n : ℕ) := (D.frames.filter (fun x => decide (A.length x + n ≤ N))).flatMap
  fun x => (D.reps x none).map fun w => (x,w)

omit [DecidableEq A.Frame] [DecidableEq G] in
include hd in
theorem keys_iff (n : ℕ) (x : A.Frame) (w : G) :
    (x,w) ∈ keys A D N n ↔ A.length x + n ≤ N ∧ w ∈ D.reps x none := by
  simp only [keys,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨_,hx⟩,_,hw,rfl,rfl⟩
    exact ⟨hx,hw⟩
  rintro ⟨hx,hw⟩
  exact ⟨x,⟨(hd.frames _).mpr (by omega),hx⟩,w,hw,rfl,rfl⟩

def fetch (k : A.Frame × G) : List ((A.Frame × G) × Result (G × K)) → Result (G × K)
  | [] => none
  | (j,y) :: l => if k = j then y else fetch k l

omit [Group K] in
theorem fetch_map (k : A.Frame × G) (s : List (A.Frame × G)) (h : k ∈ s)
    (a : A.Frame × G → Result (G × K)) :
    fetch A k (s.map fun j => (j,a j)) = a k := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    rw [List.map_cons,fetch]
    split
    · rename_i e
      rw [e]
    · rename_i e
      exact ih ((List.mem_cons.mp h).resolve_left e)

def save (n : ℕ) (c : Cache A K) (k : A.Frame × G) :=
  (cell A D n c k.1 k.2).bind fun y => .done (k,y)

def layer (n : ℕ) (c : Cache A K) : Plan (G × K) (Cache A K) :=
  (Query.visit (save A D n c) (keys A D N n)).bind fun l =>
    .done (fun x w => fetch A (x,w) l)

include hd hs in
theorem layer_good (hp : Law A P) :
    Good A f P D N n ((layer A D N n c).run service) := by
  intro x hx w hw g
  simp only [layer,Query.run_bind,Query.visit_run,save,Query.run]
  rw [fetch_map A _ _ ((keys_iff A f P D N hd n x w).mpr ⟨hx,hw⟩)
    (fun j => (cell A D n c j.1 j.2).run service)]
  exact cell_iff A f P D N hd service hs hx hp hw g

end Prefix

end Mixed
end GI.LogSquared.Positions
end

