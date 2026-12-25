module

public import GIReduce.Bound.Ordinary.Linked.Run
public import GITheory.Bound.Linked.Colors
public import GITheory.Bound.Linked.Control

@[expose] public section

/-!
# The local diagonal as another projection problem

The group for this problem is the full source row stabilizer.
The projected action is supported on just that fiber. Every
kernel element therefore fixes the masked source string.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (t : Input d m s k n G Q)
    (i : Fin k)

instance decides : DecidablePred (· ∈ t.S.fiber i) :=
  fun x => decidable_of_iff _ (t.incidence_eq i x)

def subgroupList := Sift.stabilizerList t.S.labels i t.generators

theorem subgroupList_eq : listGroup (t.subgroupList i) = t.S.isotropy i := by
  rw [subgroupList,Sift.stabilizerList_correct,t.generated,top_inf_eq]

def subgroupGens := Service.fullList _ (t.subgroupList i) (t.subgroupList_eq i)

theorem subgroupGens_eq : listGroup (t.subgroupGens i) = ⊤ :=
  Service.fullList_eq _ _ _

theorem subgroupGens_length : (t.subgroupGens i).length ≤ t.width^3 := by
  rw [subgroupGens,Service.fullList,Service.liftList_length]
  have h : (t.subgroupList i).length ≤ k * (2 * t.generators.length) := by
    simpa only [subgroupList,Fintype.card_fin] using Sift.stabilizerList_length t.S.labels i t.generators
  exact h.trans (Tables.Size.mul (Tables.Size.one (le_of_lt t.dimensions.2.2.1))
    (Tables.Size.mul (Tables.Size.one t.minWidth) (Tables.Size.one t.dimensions.2.2.2.2.1)))

variable (hb : GammaHat d t.S.points.toPerm.range) (z : G)

def entryProblem (hb : GammaHat d t.S.points.toPerm.range) (z : G) :
    Matching.Problem d m n n (t.S.isotropy i) where
  cover := t.cover.comp (t.S.isotropy i).subtype
  faithful := t.faithful.comp (t.S.isotropy i).subtype_injective
  top := (t.S.focused i).toPerm
  bounded := t.S.focused_class i hb
  coset := ⟨t.subgroupGens i,1⟩
  action := t.S.focused i
  source := t.S.masked t.source i
  target := t.S.shifted t.target i z

theorem local_width : (t.entryProblem i hb z).width ≤ t.width^3 := by
  have hh : t.width ≤ t.width^3 := Nat.le_self_pow (by decide) _
  obtain ⟨hm,_,_,hn,_⟩ := t.dimensions
  exact Matching.Problem.width_le _ (t.large.trans hh) (hm.trans hh) (hn.trans hh) (hn.trans hh)
    (t.subgroupGens_length i)

theorem local_uniform : (t.entryProblem i hb z).Uniform := by
  let x := t.entryProblem i hb z
  intro g hg
  have he : (t.S.focused i).toPerm g.val = 1 :=
    congrArg Subtype.val (show x.projection g = 1 from hg)
  intro y
  exact congrArg x.source (((t.S.focused i).ker_iff_fixed g.val).mp he y).symm

theorem whole (g : t.S.isotropy i) : g ∈ (t.entryProblem i hb z).coset.solutions := by
  change g * (1 : t.S.isotropy i)⁻¹ ∈ listGroup (t.subgroupGens i)
  rw [t.subgroupGens_eq]
  exact Subgroup.mem_top _

theorem local_log :
    Nat.clog 2 (Nat.card (t.entryProblem i hb z).Q) ≤
      Nat.clog 2 (Nat.card (t.S.focused i).toPerm.range) :=
  Nat.clog_mono_right 2 (Subgroup.card_le_of_le (t.entryProblem i hb z).subgroup)

end GI.Faithful.Linked.Input
