module

public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Derived
public import GIReduce.Vector.Homogeneous.Quartic.System.Local
public import GIReduce.Vector.Affine.Search.Node

@[expose] public section

/-!
# Full preimage lists and the derived-series test on a cover

Only the starting subgroup of the descending series needs a full preimage
list. Later lists need only have the correct image. Joining to a current
full preimage automatically restores the invisible kernel.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Quartic GI.Vector.Affine.Search Subgroup

variable {p d u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

def full (E : Subgroup A.top.ker) : Subgroup N.G :=
  (E.map A.top.ker.subtype).comap A.denote

theorem full_image (E : Subgroup A.top.ker) :
    (A.full E).map A.denote = E.map A.top.ker.subtype :=
  map_comap_eq_self_of_surjective A.onto _

theorem full_top : A.full ⊤ = listGroup A.roots := by
  rw [full,Subgroup.map_top,subtype_range,A.relative_kernel]
  rfl

theorem full_bot : A.full ⊥ = A.denote.ker := by
  rw [full,Subgroup.map_bot]
  rfl

theorem kernel_size : Nat.card A.top.ker ≤ 2 ^ (Fintype.card P ^ 2) := by
  have h := card_le_degree_pow N.π N.faithful
  rw [show Nat.card P = Fintype.card P from Nat.card_eq_fintype_card,← pow_two] at h
  exact A.kernel_order.trans ((Nat.card_le_card_of_surjective _ A.onto).trans h)

structure CoreRows (E : Subgroup A.top.ker) where
  gens : List N.G
  generated : listGroup gens = A.full E
  short : gens.length ≤ Fintype.card P ^ 2

namespace CoreRows

variable {A} {E R Z : Subgroup A.top.ker} (x : A.CoreRows E)

theorem image : (listGroup x.gens).map A.denote = E.map A.top.ker.subtype := by
  rw [x.generated,A.full_image]

theorem invisible : A.denote.ker ≤ listGroup x.gens := by
  rw [x.generated]
  exact A.denote.ker_le_comap _

def node (hn : (E.map A.top.ker.subtype).Normal) : Node N.G (Fintype.card P) :=
  ⟨A.full E,Subgroup.normal_comap _,x.gens,x.generated,x.short⟩

variable [DecidableEq P]

def pack {A : Relative N u w t} {E : Subgroup A.top.ker}
    (s : List N.G) (hs : listGroup s = A.full E) : A.CoreRows E :=
  ⟨N.domain.reduce s,(N.domain.reduce_eq s).trans hs,N.domain.reduce_bound s⟩

def roots (A : Relative N u w t) : A.CoreRows ⊤ := pack A.roots A.full_top.symm

def zero (A : Relative N u w t) (s : List N.G) (hs : listGroup s = A.denote.ker) :
    A.CoreRows ⊥ := pack s (hs.trans A.full_bot.symm)

def join (B : Node N.G (Fintype.card P)) (hb : B.group.map A.denote = R.map A.top.ker.subtype) :
    A.CoreRows (E ⊔ R) := by
  refine pack (x.gens ++ B.gens) ?_
  have h : A.denote.ker ≤ listGroup (x.gens ++ B.gens) := by
    rw [listGroup_append]
    exact x.invisible.trans le_sup_left
  rw [← comap_map_eq_self h,listGroup_append,B.generated,Subgroup.map_sup,x.image,hb,
    full,Subgroup.map_sup]

variable (r : A.CoreRows R) (hn : (R.map A.top.ker.subtype).Normal)

def step : ℕ → Node N.G (Fintype.card P)
  | 0 => r.node hn
  | j+1 => (step j).derived N.domain N.gens N.generated

theorem step_image (j : ℕ) :
    (r.step hn j).group.map A.denote = (term R j).map A.top.ker.subtype := by
  induction j with
  | zero => rw [step,term_zero]; exact A.full_image _
  | succ j ih =>
    rw [step,Node.derived,term_succ]
    simp only [map_commutator,ih]

def test (z : A.CoreRows Z) (hz : (Z.map A.top.ker.subtype).Normal) (j : ℕ) :=
  (z.node hz).includes N.domain (r.step hn j).gens

theorem test_iff (z : A.CoreRows Z) (hz : (Z.map A.top.ker.subtype).Normal) (j : ℕ) :
    r.test hn z hz j = true ↔ term R j ≤ Z := by
  rw [test,Node.includes_iff,Node.generated]
  change (r.step hn j).group ≤ (Z.map A.top.ker.subtype).comap A.denote ↔ _
  rw [← map_le_iff_le_comap,r.step_image,map_le_map_iff_of_injective A.top.ker.subtype_injective]

end CoreRows

end GI.Vector.Homogeneous.Relative
