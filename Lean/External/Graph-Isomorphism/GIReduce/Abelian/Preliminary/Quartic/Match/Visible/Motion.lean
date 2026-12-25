module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Transport
public import GIReduce.Abelian.Preliminary.Quartic.Match.Motion

@[expose] public section

/-!
# The visible motion on the selected rows

The permutation of all the padded rows is first constructed on the
cover. Its kernel contains the invisible subgroup, so it defines the
required motion on the quotient. The formula for a lifted generator
will be used to write the matching request on the machine.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Abelian.Heavy.Compute.Central GI.Faithful Subgroup Function

variable {H G Q I : Type} [Group H] [Group G] [Group Q] [DecidableEq H] [DecidableEq I]
    {K : I → Type} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {q : H →* G} {π : G →* Q} {e : π.ker ≃* (∀ i, K i)}
    {n : ℕ} {C : Chart H Q I n} (h : C.Valid q π e)
    {E : ∀ i, Subgroup (K i)} [∀ i, (E i).Normal] (ha : ∀ i, Heavy.Accept (E i))

    {T : Type} [Group T] (M : Match.Common π e T)

namespace Valid


variable {k w : ℕ} (hw : ∀ i, (h.board ha i).points.length ≤ w)

theorem invisible_fixed : q.ker ≤ ((h.rowAction ha M).marks hw).ker := by
  intro g hg
  have hq : q g = 1 := hg
  have hk : g ∈ C.top.ker := by
    rw [h.top, MonoidHom.mem_ker, MonoidHom.comp_apply,hq,map_one]
  let x : C.top.ker := ⟨g,hk⟩
  refine Equiv.ext fun ⟨i,z⟩ => (h.row_fixed ha M hw x i).mpr ?_ z
  have he : Direct.toKernel q π C.top h.top x = 1 := Subtype.ext hq
  change e (Direct.toKernel q π C.top h.top x) i ∈ _
  rw [he,map_one,Pi.one_apply]
  exact one_mem _

def rowMarks : G →* Equiv.Perm (I × Fin w) :=
  q.liftOfSurjective h.onto ⟨(h.rowAction ha M).marks hw,h.invisible_fixed ha M hw⟩

theorem rowMarks_apply (g : H) :
    h.rowMarks ha M hw (q g) = (h.rowAction ha M).marks hw g :=
  q.liftOfRightInverse_comp_apply _ (rightInverse_surjInv h.onto)
    ⟨(h.rowAction ha M).marks hw,h.invisible_fixed ha M hw⟩ g

variable (u : I ≃ Fin k)

def letters : G →* Perm (k*w) :=
  (Wreath.blockLetters u w).permCongrHom.toMonoidHom.comp (h.rowMarks ha M hw)

theorem letters_apply (g : H) (i : I) (z : Fin w) :
    h.letters ha M hw u (q g) (Wreath.blockLetters u w (i,z)) =
      Wreath.blockLetters u w ((h.rowAction ha M).translate hw g (i,z)) := by
  change ((Wreath.blockLetters u w).permCongr (h.rowMarks ha M hw (q g))) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,h.rowMarks_apply]
  rfl

theorem letters_owner (hp : Surjective π) (g : G) (z : Fin (k*w)) :
    Wreath.disjointOwner u w (h.letters ha M hw u g z) =
      M.indices hp u (π g) (Wreath.disjointOwner u w z) := by
  obtain ⟨g,rfl⟩ := h.onto g
  obtain ⟨⟨i,z⟩,rfl⟩ := (Wreath.blockLetters u w).surjective z
  rw [h.letters_apply,Wreath.disjointOwner_eq,Board.RowAction.translate,Wreath.disjointOwner_eq]
  change _ = (u.permCongr (M.rows hp (π (q g)))) _
  rw [Equiv.permCongr_apply,u.symm_apply_apply,M.rows_apply]
  rfl

theorem letters_fixed (x : C.top.ker) (i : I) :
    (∀ z, Wreath.disjointOwner u w z = u i → h.letters ha M hw u (q x.val) z = z) ↔
      h.entry i x ∈ centralizer (E i : Set (K i)) := by
  rw [← h.row_fixed ha M hw]
  constructor
  · intro hf z
    have hz := hf _ (Wreath.disjointOwner_eq u i z)
    rw [h.letters_apply] at hz
    exact (Wreath.blockLetters u w).injective hz
  intro hf z hz
  obtain ⟨⟨j,b⟩,rfl⟩ := (Wreath.blockLetters u w).surjective z
  rw [Wreath.disjointOwner_eq,u.injective.eq_iff] at hz
  subst j
  rw [h.letters_apply]
  exact congrArg (Wreath.blockLetters u w) (hf b)

def motion (hp : Surjective π) : Match.Motion π e E u w where
  rows := M.indices hp u
  marks := h.letters ha M hw u
  moves := h.letters_owner ha M hw u hp
  silent x i := by
    obtain ⟨g,hg⟩ := h.onto x.val
    have hk : g ∈ C.top.ker := by
      rw [h.top,MonoidHom.mem_ker,MonoidHom.comp_apply,hg]
      exact x.property
    let y : C.top.ker := ⟨g,hk⟩
    have he : Direct.toKernel q π C.top h.top y = x := Subtype.ext hg
    rw [← hg,h.letters_fixed ha M hw u y]
    change e (Direct.toKernel q π C.top h.top y) i ∈ _ ↔ _
    rw [he]

end Valid
end GI.Abelian.Preliminary.Cover.Chart

