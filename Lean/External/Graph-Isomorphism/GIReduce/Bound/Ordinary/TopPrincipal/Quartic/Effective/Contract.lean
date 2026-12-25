module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Fourth

@[expose] public section

/-!
# Applying a product of local rows to a full fourth power

Every coefficient is obtained by multiplying the individual slot
entries, in the given order. The contraction accepts arbitrary lists of
output indices and reads each supplied local row once per input entry.
-/

namespace GI.Vector.Coordinates.Decompose.Effective

variable {F X R T : Type} {I : X → Type} [One F] (f : ∀ q : Op F, Reply q)

def weight (u : X → F) : List X → Plan F F
  | [] => .done 1
  | i :: xs => (weight u xs).bind fun b => .ask (.mul (u i) b) fun a => .done a

theorem weight_count (u : X → F) (xs : List X) :
    ((weight u xs).requests f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [weight,Query.requests_bind,List.length_append,ih,Query.requests,List.length_cons,
      List.length_nil]

variable [Zero F]

def contract (xs : List X) (p : R → X → F) : Entries R F → Plan F F
  | [] => .done 0
  | (j,y) :: t => (weight (p j) xs).bind fun u =>
    .ask (.mul u y) fun v =>
    (contract xs p t).bind fun w => .ask (.add v w) fun z => .done z

theorem contract_count (xs : List X) (p : R → X → F) (v : Entries R F) :
    ((contract xs p v).requests f).length = v.length * (xs.length + 2) := by
  induction v with
  | nil => simp only [contract,Query.requests,List.length_nil,Nat.zero_mul]
  | cons u t ih =>
    rcases u with ⟨j,y⟩
    simp only [contract,Query.requests_bind,Query.requests,List.length_append,List.length_cons,
      List.length_nil,weight_count,ih,Nat.succ_mul]
    omega

namespace Input

variable (D : Input F X R I) [DecidableEq R] (z : Pivot R F)
    (rows : List T) (p : T → Four (∀ i, I i) → X → F) (v : R → F)

def project : Plan F (Entries T F) :=
  (D.power z v).bind fun w => Query.visit (fun i =>
    (contract D.slots (p i) w).bind fun a => .done (i,a)) rows

theorem project_count :
    ((D.project z rows p v).requests f).length ≤
      D.columns.length * (D.cost + 1) + (D.columns.length ^ 2 + D.columns.length ^ 4) +
        rows.length * (D.columns.length ^ 4 * (D.slots.length + 2)) := by
  rw [project,Query.requests_bind,List.length_append]
  apply Nat.add_le_add (D.power_count f z v)
  apply Query.visit_count
  intro i _
  simp only [Query.requests_bind,Query.requests,List.append_nil,contract_count,power_length,
    Nat.le_refl]

end Input

end GI.Vector.Coordinates.Decompose.Effective

namespace GI.Vector.Coordinates.Decompose.Effective

open Module

variable {F X R : Type} [Field F] [DecidableEq F] [Fintype X]

theorem weight_run {xs : List X} (h : Listing xs) (u : X → F) :
    (weight u xs).run arithmetic = ∏ i, u i := by
  classical
  have he (l : List X) : (weight u l).run arithmetic = (l.map u).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [weight,Query.run_bind,Query.run,arithmetic,ih,List.map_cons,List.prod_cons,Query.run]
  rw [he,← List.prod_toFinset _ h.nodup,h.univ]

theorem contract_run [Fintype R] {xs : List X} (hx : Listing xs)
    {ys : List R} (hy : Listing ys) (p : R → X → F) (v : R → F) :
    (contract xs p (load ys v)).run arithmetic = ∑ j, (∏ i, p j i) * v j := by
  rw [← dot_load hy]
  suffices ∀ t : Entries R F, (contract xs p t).run arithmetic =
      (dot (fun j => ∏ i, p j i) t).run arithmetic from this _
  intro t
  induction t with
  | nil => rfl
  | cons w t ih =>
    rcases w with ⟨j,y⟩
    simp only [contract,Query.run_bind,weight_run hx,Query.run,arithmetic,ih,dot]

theorem contract_linear {U : Type} [AddCommGroup U] [Module F U] [Fintype R]
    {xs : List X} (hx : Listing xs) {ys : List R} (hy : Listing ys)
    (a : Basis R F U) (φ : Dual F U) (p : R → X → F) (hp : ∀ j, ∏ i, p j i = φ (a j)) (x : U) :
    (contract xs p (load ys (a.repr x))).run arithmetic = φ x := by
  rw [contract_run hx hy]
  calc
    _ = ∑ j, a.repr x j • φ (a j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hp,smul_eq_mul,mul_comm]
    _ = _ := by simpa only [map_sum,map_smul] using congrArg φ (a.sum_repr x)

end GI.Vector.Coordinates.Decompose.Effective
