module

public import GIReduce.Bound.LogSquared.Boards.Padded

@[expose] public section

/-!
# Descending the padded short action through the invisible subgroup
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Boards
open GI.Abelian GI.Abelian.Preliminary GI.Abelian.Preliminary.Cover
open GI.Abelian.Heavy.Compute.Central GI.Faithful Subgroup Function

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n : ℕ} {C : Chart H Q I n} (h : C.Valid q π e)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))

    {T : Type} [Group T] (M : Match.Common π e T)

variable (l : List H) (hl : listGroup l = ⊤)

def system : System (h.board ha) H :=
  ⟨h.rowAction ha M,C.rows,C.complete,l,hl⟩

theorem inner_system : Inner (system h ha M l hl) := by
  intro x
  refine ⟨x.val,h.row_inner ha M x,?_⟩
  ext y
  rfl

def actionOnRows := padded (system h ha M l hl) (inner_system h ha M l hl)

theorem row_fixed (x : C.top.ker) (i : I) :
    (∀ a, actionOnRows h ha M l hl x.val (i,a) = (i,a)) ↔
      h.entry i x ∈ centralizer (E i : Set (K i)) := by
  rw [← mem_comap,← h.board_kernel ha,MonoidHom.mem_ker]
  exact row_inner _ x.val i (h.row_inner ha M x i) x (by ext y; rfl)
    (inner_system h ha M l hl)

theorem invisible_fixed : q.ker ≤ (actionOnRows h ha M l hl).ker := by
  intro g hg
  have hq : q g = 1 := hg
  have hk : g ∈ C.top.ker := by
    rw [h.top, MonoidHom.mem_ker, MonoidHom.comp_apply,hq,map_one]
  let x : C.top.ker := ⟨g,hk⟩
  refine Equiv.ext fun ⟨i,z⟩ => (row_fixed h ha M l hl x i).mpr ?_ z
  have he : Direct.toKernel q π C.top h.top x = 1 := Subtype.ext hq
  change e (Direct.toKernel q π C.top h.top x) i ∈ _
  rw [he,map_one,Pi.one_apply]
  exact one_mem _

abbrev rowWidth := width (system h ha M l hl)

def rowMarks : G →* Equiv.Perm (I × Fin (rowWidth h ha M l hl)) :=
  q.liftOfSurjective h.onto ⟨actionOnRows h ha M l hl,invisible_fixed h ha M l hl⟩

theorem rowMarks_apply (g : H) :
    rowMarks h ha M l hl (q g) = actionOnRows h ha M l hl g :=
  q.liftOfRightInverse_comp_apply _ (rightInverse_surjInv h.onto)
    ⟨actionOnRows h ha M l hl,invisible_fixed h ha M l hl⟩ g

end GI.LogSquared.Boards
end
