module

public import GIReduce.LogSquared.Tables.Chain
public import GITheory.Group.Services.Search.Regular

@[expose] public section

/-!
# Building a chain by fixing points in a second action

Each point costs at most the size of its orbit. Repeated stabilizers
are discarded by comparing the computed coset counts. The second
action need not be the action on the original rows.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]
variable {B m : ℕ} (D : Listing T)

theorem Node.equal {S U : Node T} (h : S.group = U.group) : S = U := by
  cases S with
  | mk s hs =>
    cases U with
    | mk u hu =>
      change s = u at h
      subst u
      rw [Subsingleton.elim hs hu]

def extend {S U : Node T} (h : S.group ≤ U.group) (hw : S.group.relIndex U.group ≤ B)
    (C : Chain B U) : Chain B S :=
  if he : (S.points D).length = (U.points D).length then
    have heq : S.group = U.group := by
      have := D.finite
      exact h.eq_or_lt.resolve_right fun hl => (S.decreases D U hl).ne he.symm
    Node.equal heq.symm ▸ C
  else
    .down (lt_of_le_of_ne h (fun h => he (congrArg (fun X : Node T => (X.points D).length)
      (Node.equal h)))) hw C

variable {X : Type} [DecidableEq X] (τ : RightAction T X)

def fixed : List X → Node T
  | [] => ⟨⊤,fun _ => isTrue (Subgroup.mem_top _)⟩
  | x :: xs =>
    let A := fixed xs
    ⟨A.group ⊓ τ.stabilizer x,fun g =>
      let := A.test
      decidable_of_iff (g ∈ A.group ∧ τ.act x g = x) Iff.rfl⟩

theorem fixed_iff (xs : List X) (g : T) :
    g ∈ (fixed τ xs).group ↔ ∀ x ∈ xs, τ.act x g = x := by
  induction xs with
  | nil => exact iff_of_true (Subgroup.mem_top _) (fun _ h => False.elim (List.not_mem_nil h))
  | cons x xs ih =>
    change (g ∈ (fixed τ xs).group ∧ τ.act x g = x) ↔ _
    rw [ih,List.forall_mem_cons,and_comm]

theorem fixed_step [Finite X] (x : X) (xs : List X) :
    (fixed τ (x::xs)).group.relIndex (fixed τ xs).group ≤ Nat.card X := by
  let U := (fixed τ xs).group
  have he : (fixed τ (x::xs)).group.subgroupOf U = (τ.comap U.subtype).stabilizer x := by
    ext g
    exact ⟨fun h => h.2,fun h => ⟨g.property,h⟩⟩
  rw [Subgroup.relIndex,he]
  exact Service.stab_bound _ _

def fixChain [Finite X] (h : Nat.card X ≤ B) : (xs : List X) → Chain B (fixed τ xs)
  | [] => .full _ rfl
  | x :: xs => extend D (show (fixed τ (x::xs)).group ≤ (fixed τ xs).group from inf_le_left)
      ((fixed_step τ x xs).trans h) (fixChain h xs)

end GI.LogSquared.Star
