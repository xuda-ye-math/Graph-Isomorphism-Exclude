module

public import GIReduce.Bound.LogSquared.Factors.Copies
public import GIReduce.Table.Fixed.Coordinates.Reach

@[expose] public section

/-!
# The parent action on the orbit of a simple seed

Each comparison is one membership test in a computed normal closure.
The default in the finite search is unreachable by orbit coverage.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable {x : Joint.Section d s H} (z : x.Seed)

def matchesAt (g : H) (i : z.Index) : Bool :=
  @decide (z.moved (z.pos i) = z.moved g) (z.test _ _)

def locate (g : H) : z.Index :=
  ((List.finRange _).find? (matchesAt z g)).getD ⟨0,z.positive⟩

theorem locate_spec (g : H) : z.moved (z.pos (locate z g)) = z.moved g := by
  unfold locate
  cases he : (List.finRange _).find? (matchesAt z g) with
  | some i =>
    have hh := List.find?_some he
    unfold matchesAt at hh
    exact @of_decide_eq_true _ (z.test (z.pos i) g) hh
  | none =>
    obtain ⟨r,hr,hg⟩ := z.covers.2 g
    obtain ⟨i,rfl⟩ := List.get_of_mem hr
    exact (List.find?_eq_none.mp he i (List.mem_finRange i)
      (by unfold matchesAt; exact @decide_eq_true _ (z.test (z.pos i) g) hg)).elim

def slots : RightAction x.acting z.Index where
  act i g := locate z (z.pos i * g.val)
  act_one i := z.unique ((locate_spec z _).trans (by rw [Subgroup.coe_one,mul_one]))
  act_mul i g h := by
    apply z.unique
    simp only [Subgroup.coe_mul,← mul_assoc,locate_spec]
    rw [Joint.Section.Seed.moved,x.shifts.act_mul,Joint.Section.Seed.moved,x.shifts.act_mul _ (z.pos (locate z _)) h.val]
    exact congrArg (fun A => x.shifts.act A h.val) (locate_spec z _).symm

theorem slots_spec (i : z.Index) (g : x.acting) :
    z.moved (z.pos ((slots z).act i g)) = x.shifts.act (z.moved (z.pos i)) g.val :=
  (locate_spec z _).trans (x.shifts.act_mul _ _ _)


end GI.LogSquared.Wide.Factors
end
