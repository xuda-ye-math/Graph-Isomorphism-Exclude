module

public import GITheory.Group.Height.Layer
public import GITheory.Group.Height.Price

@[expose] public section

/-!
# Weighted height classes

A layer is specified by all its simple quotients and its abelianization.
The action requirement is expressed on a normal subgroup of the
ambient group. That subgroup has a low-height quotient and stabilizes
the kernel of the individual simple quotient. For type I it must
also induce an inner automorphism. Normality supplies the same
condition on all conjugates of that kernel.
-/

namespace GI.Height

open Function

variable {G T : Type} [Group G] [Group T] {F D : Subgroup G} [F.Normal]

structure Controls (p : F →* T) (d : G) : Prop where
  kernel : ∀ x : F, p x = 1 → p (MulAut.conjNormal d x) = 1
  inner : TypeI T → ∃ s : T, ∀ x : F, p (MulAut.conjNormal d x) = s * p x * s⁻¹

theorem Controls.of_inner {p : F →* T} {d : G} (s : T)
    (hs : ∀ x, p (MulAut.conjNormal d x) = s * p x * s⁻¹) : Controls p d :=
  ⟨fun x hx => by rw [hs,hx,mul_one,mul_inv_cancel],fun _ => ⟨s,hs⟩⟩

theorem Controls.of_mem (p : F →* T) {d : G} (hd : d ∈ F) : Controls p d := by
  let y : F := ⟨d,hd⟩
  apply of_inner (p y)
  intro x
  rw [← map_inv,← map_mul,← map_mul]
  rfl

/-- Membership in a height class. Recursive calls always decrease
the level, since every nonabelian simple price is strictly positive. -/
def At : (j : ℕ) → (G : Type) → [Group G] → [Finite G] → Prop
  | 0, G, _, _ => Subsingleton G
  | j+1, G, _, _ =>
      ∃ (F : Subgroup G) (_ : F.Normal), Layer F ∧ At j (G ⧸ F) ∧
        ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
          (p : F →* T), Surjective p → price T ≤ j+1 ∧
            ∃ (D : Subgroup G) (_ : D.Normal), At (j+1-price T) (G ⧸ D) ∧
              ∀ d ∈ D, Controls p d
termination_by j => j
decreasing_by all_goals first | omega | exact Nat.sub_lt (Nat.succ_pos _) (price_pos T)

variable [Finite G] [Finite T] {j : ℕ}

def Paid (j : ℕ) (p : F →* T) : Prop :=
  price T ≤ j ∧ ∃ (D : Subgroup G) (_ : D.Normal), At (j-price T) (G ⧸ D) ∧
    ∀ d ∈ D, Controls p d

def Witness (j : ℕ) (F : Subgroup G) [F.Normal] : Prop :=
  Layer F ∧ At j (G ⧸ F) ∧
    ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
      (p : F →* T), Surjective p → Paid (j+1) p

theorem At.zero (G : Type) [Group G] [Finite G] : At 0 G ↔ Subsingleton G := by
  rw [At]

theorem At.succ (j : ℕ) (G : Type) [Group G] [Finite G] :
    At (j+1) G ↔ ∃ (F : Subgroup G) (_ : F.Normal), Witness j F := by
  rw [At]
  rfl

theorem Witness.at_succ (h : Witness j F) : At (j+1) G :=
  (At.succ _ _).mpr ⟨F,inferInstance,h⟩

theorem Witness.abelian (F : Subgroup G) [F.Normal] [IsMulCommutative F] (h : At j (G ⧸ F)) :
    Witness j F := by
  refine ⟨Layer.abelian _,h,?_⟩
  intro T _ _ _ _ p hp
  exact (Group.IsPerfect.not_isSolvable T (Group.isSolvable_of_surjective hp)).elim

end GI.Height

