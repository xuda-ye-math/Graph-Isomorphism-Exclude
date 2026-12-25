module

public import GIReduce.Bound.LogSquared.Boards.Chart

@[expose] public section

/-!
# The short representation realizes the original matching interface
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

variable {k : ℕ}
variable (u : I ≃ Fin k)

def shortLetters : G →* Perm (k*(rowWidth h ha M l hl)) :=
  (Wreath.blockLetters u (rowWidth h ha M l hl)).permCongrHom.toMonoidHom.comp (rowMarks h ha M l hl)

theorem letters_apply (g : H) (i : I) (z : Fin (rowWidth h ha M l hl)) :
    shortLetters h ha M l hl u (q g) (Wreath.blockLetters u (rowWidth h ha M l hl) (i,z)) =
      Wreath.blockLetters u (rowWidth h ha M l hl) (translateRow (system h ha M l hl) g (i,z)) := by
  change ((Wreath.blockLetters u (rowWidth h ha M l hl)).permCongr (rowMarks h ha M l hl (q g))) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,rowMarks_apply]
  rfl

theorem letters_owner (hp : Surjective π) (g : G) (z : Fin (k*(rowWidth h ha M l hl))) :
    Wreath.disjointOwner u (rowWidth h ha M l hl) (shortLetters h ha M l hl u g z) =
      M.indices hp u (π g) (Wreath.disjointOwner u (rowWidth h ha M l hl) z) := by
  obtain ⟨g,rfl⟩ := h.onto g
  obtain ⟨⟨i,z⟩,rfl⟩ := (Wreath.blockLetters u (rowWidth h ha M l hl)).surjective z
  rw [letters_apply,Wreath.disjointOwner_eq,translateRow,Wreath.disjointOwner_eq]
  change _ = (u.permCongr (M.rows hp (π (q g)))) _
  rw [Equiv.permCongr_apply,u.symm_apply_apply,M.rows_apply]
  rfl

theorem letters_fixed (x : C.top.ker) (i : I) :
    (∀ z, Wreath.disjointOwner u (rowWidth h ha M l hl) z = u i → shortLetters h ha M l hl u (q x.val) z = z) ↔
      h.entry i x ∈ centralizer (E i : Set (K i)) := by
  rw [← row_fixed h ha M l hl]
  constructor
  · intro hf z
    have hz := hf _ (Wreath.disjointOwner_eq u i z)
    rw [letters_apply] at hz
    exact (Wreath.blockLetters u (rowWidth h ha M l hl)).injective hz
  intro hf z hz
  obtain ⟨⟨j,b⟩,rfl⟩ := (Wreath.blockLetters u (rowWidth h ha M l hl)).surjective z
  rw [Wreath.disjointOwner_eq,u.injective.eq_iff] at hz
  subst j
  rw [letters_apply]
  exact congrArg (Wreath.blockLetters u (rowWidth h ha M l hl)) (hf b)

def motion (hp : Surjective π) : Match.Motion π e E u (rowWidth h ha M l hl) where
  rows := M.indices hp u
  marks := shortLetters h ha M l hl u
  moves := letters_owner h ha M l hl u hp
  silent x i := by
    obtain ⟨g,hg⟩ := h.onto x.val
    have hk : g ∈ C.top.ker := by
      rw [h.top,MonoidHom.mem_ker,MonoidHom.comp_apply,hg]
      exact x.property
    let y : C.top.ker := ⟨g,hk⟩
    have he : Direct.toKernel q π C.top h.top y = x := Subtype.ext hg
    rw [← hg,letters_fixed h ha M l hl u y]
    change e (Direct.toKernel q π C.top h.top y) i ∈ _ ↔ _
    rw [he]

end GI.LogSquared.Boards
end
