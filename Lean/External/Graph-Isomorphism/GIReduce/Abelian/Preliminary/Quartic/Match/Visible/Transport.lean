module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Prepare
public import GIReduce.Abelian.Preliminary.Quartic.Match.Transport

@[expose] public section

/-!
# Conjugation on a chart transports the prepared boards

The common coordinates witness where a row goes. The resulting
map on each board is simply conjugation on the original permutation
cover, restricted to the accepted subgroup there.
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


omit [DecidableEq H] [DecidableEq I] [∀ i, Finite (K i)] in
theorem entry_transport (g : H) (i j : I) (hij : M.permutation (q g) i = j) :
    ∃ f : K i ≃* K j, ∀ x : C.top.ker,
      h.entry j (MulAut.conjNormal g x) = f (h.entry i x) := by
  subst j
  let a := M.move (q g) i
  refine ⟨(M.coord i).trans (a.2.trans (M.coord a.1).symm),?_⟩
  intro x
  have carry := M.move_spec (q g) i (Direct.toKernel q π C.top h.top x)
  have he : Direct.toKernel q π C.top h.top (MulAut.conjNormal g x) =
      MulAut.conjNormal (q g) (Direct.toKernel q π C.top h.top x) := by
    apply Subtype.ext
    change q (g*x.val*g⁻¹) = q g*q x.val*(q g)⁻¹
    rw [map_mul,map_mul,map_inv]
  change e (Direct.toKernel q π C.top h.top (MulAut.conjNormal g x)) a.1 =
    (M.coord a.1).symm (a.2 (M.atRow i (Direct.toKernel q π C.top h.top x)))
  rw [he]
  apply (M.coord a.1).injective
  rw [MulEquiv.apply_symm_apply]
  exact carry

def rowAction : Board.RowAction (h.board ha) H where
  act := MulAut.conjNormal
  rows := M.permutation.comp q
  denom g i j hij x := by
    obtain ⟨f,hf⟩ := h.entry_transport M g i j hij
    rw [(h.board_spec ha j).1,(h.board_spec ha i).1,MonoidHom.mem_ker,MonoidHom.mem_ker,hf,
      map_eq_one_iff _ f.injective]
  source g i j hij x := by
    obtain ⟨f,hf⟩ := h.entry_transport M g i j hij
    rw [(h.board_spec ha j).2,(h.board_spec ha i).2,mem_comap,mem_comap,hf,
      ← (ha i).transport (ha j) f]
    constructor
    · rintro ⟨z,hz,hz'⟩
      exact f.injective hz' ▸ hz
    exact fun hx => ⟨_,hx,rfl⟩

theorem row_inner (x : C.top.ker) (i : I) :
    (h.rowAction ha M).rows x.val i = i := by
  let y := Direct.toKernel q π C.top h.top x
  exact congrArg Prod.fst (M.move_kernel y i)

theorem row_fixed {w : ℕ} (hw : ∀ i, (h.board ha i).points.length ≤ w)
    (x : C.top.ker) (i : I) :
    (∀ a : Fin w, (h.rowAction ha M).marks hw x.val (i,a) = (i,a)) ↔
      h.entry i x ∈ centralizer (E i : Set (K i)) := by
  rw [← mem_comap,← h.board_kernel ha,MonoidHom.mem_ker]
  exact (h.rowAction ha M).translate_inner hw x.val i (h.row_inner ha M x i) x (by
    ext z
    rfl)

end Valid
end GI.Abelian.Preliminary.Cover.Chart

