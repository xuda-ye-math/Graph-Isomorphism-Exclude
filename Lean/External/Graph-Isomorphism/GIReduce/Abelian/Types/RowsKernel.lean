module

public import GITheory.Abelian.Types.RowsPull
public import GIReduce.Abelian.Types.LocalKernel
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

/-!
# Source generators for arbitrary compatible rows

Over trivial top, every row uses exactly the original kernel elements
in the subgroup of a successful cell. Restrict these lists by paired
sifting and insert them one coordinate at a time.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

variable (L : p.Recovery) (M : I → I → Option (GeneratorCoset G))

def Exact : Prop := ∀ i j, (GeneratorCoset.interpret (M i j)).solutions = S.table i j

def entry (q : Q) (i : I) := M i (S.action.act i q)

def localList (q : Q) (i : I) := L.kernel (S.entry M q i)

theorem restricted_iff (h : S.Exact M) {w : S.group} (hw : w ∈ S.solutions)
    (i : I) (g : H) :
    g ∈ listGroup (S.localList L M (S.outer w) i) ↔
      g.val * S.atRow w i ∈ S.table i (S.action.act i (S.outer w)) := by
  have he : (GeneratorCoset.interpret (S.entry M (S.outer w) i)).solutions =
      S.table i (S.action.act i (S.outer w)) := h i _
  have hi := hw i
  rw [← he] at hi ⊢
  unfold localList
  cases hc : S.entry M (S.outer w) i with
  | none =>
    rw [hc] at hi
    contradiction
  | some c =>
    rw [hc] at hi
    change S.atRow w i ∈ RightSet (listGroup c.generators) c.rep at hi
    change g ∈ listGroup (L.restricted c.generators) ↔
      g.val * S.atRow w i ∈ RightSet (listGroup c.generators) c.rep
    rw [L.restricted_iff,rightSet_eq_of_mem hi,mul_mem_rightSet]

theorem separately_iff (h : S.Exact M) {w : S.group} (hw : w ∈ S.solutions) (f : I → H) :
    S.separately f ∈ S.source hw ↔
      ∀ i, f i ∈ listGroup (S.localList L M (S.outer w) i) := by
  rw [S.source_iff hw]
  exact forall_congr' fun i => (S.restricted_iff L M h hw i (f i)).symm

variable [DecidableEq I] (rows : List I)

def kernels (q : Q) := rows.flatMap fun i => (S.localList L M q i).map (S.single i)

theorem kernels_length (q : Q) (m : ℕ)
    (h : ∀ i j u, M i j = some u → u.generators.length ≤ m) :
    (S.kernels L M rows q).length ≤ rows.length * (m + L.extra) := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons i s ih =>
    rw [kernels,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,add_comm (s.length * _)]
    exact Nat.add_le_add (L.kernel_length _ m (h i _)) ih

theorem kernels_eq (h : S.Exact M) (hr : ∀ i, i ∈ rows)
    {w : S.group} (hw : w ∈ S.solutions) :
    listGroup (S.kernels L M rows (S.outer w)) = S.source hw ⊓ S.outer.ker := by
  have := Fintype.ofList rows hr
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi
    refine ⟨(S.separately_iff L M h hw (Pi.mulSingle i g)).mpr ?_,MonoidHom.mem_ker.mpr rfl⟩
    intro j
    by_cases hj : j = i
    · subst j
      rw [Pi.mulSingle_eq_same]
      exact Subgroup.subset_closure hg
    · rw [Pi.mulSingle_eq_of_ne hj]
      exact Subgroup.one_mem _
  · intro z hz
    obtain ⟨f,rfl⟩ := S.separately_range.ge hz.2
    change f ∈ (listGroup (S.kernels L M rows (S.outer w))).comap S.separately
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    have hs : listGroup (S.localList L M (S.outer w) i) ≤
        (listGroup (S.kernels L M rows (S.outer w))).comap (S.single i) := by
      apply (Subgroup.closure_le _).mpr
      intro z hz
      exact Subgroup.subset_closure (List.mem_flatMap.mpr ⟨i,hr i,List.mem_map.mpr ⟨z,hz,rfl⟩⟩)
    exact hs ((S.separately_iff L M h hw f).mp hz.1 i)

end GI.Abelian.Types.Projection.Rows
