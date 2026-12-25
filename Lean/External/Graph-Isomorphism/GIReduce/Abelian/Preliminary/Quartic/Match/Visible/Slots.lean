module

public import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Width
public import GIReduce.Abelian.Preliminary.Quartic.Match.Order
public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Layout

@[expose] public section

/-!
# The visible slot action determines both row destinations

The common coordinates do not enter the machine. In a linked chart
conjugating a clipped element has the same effect as clipping at the
slot written on the input row. Nontriviality makes this destination
unique. This identifies the row and the index used for mark transport.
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


omit [DecidableEq H] [∀ i, Finite (K i)] in
theorem unique_row {i j : I} (hi : Nontrivial (K i))
    (hs : ∀ x : C.top.ker, h.entry j x = 1 → h.entry i x = 1) : i = j := by
  by_contra hn
  obtain ⟨t,ht⟩ := exists_ne (1 : K i)
  let y := e.symm (Pi.mulSingle i t)
  obtain ⟨g,hg⟩ := h.onto y.val
  have hk : g ∈ C.top.ker := by
    rw [h.top, MonoidHom.mem_ker, MonoidHom.comp_apply,hg]
    exact y.property
  let x : C.top.ker := ⟨g,hk⟩
  have he : Direct.toKernel q π C.top h.top x = y := Subtype.ext hg
  have hrow (a : I) : h.entry a x = (Pi.mulSingle i t : ∀ l, K l) a := by
    change e (Direct.toKernel q π C.top h.top x) a = _
    rw [he,show y = e.symm _ from rfl,e.apply_symm_apply]
  apply ht
  have hz : h.entry j x = 1 := (hrow j).trans (Pi.mulSingle_eq_of_ne (Ne.symm hn) _)
  simpa only [hrow,Pi.mulSingle_eq_same] using hs x hz

variable {L : C.Layout} (hl : L.Linked h)

omit [DecidableEq H] [∀ i, Finite (K i)] in
include hl in
theorem slot_destination (g : H) (i j : I) (hij : L.slots g (some i) = some j) :
    M.permutation (q g) i = j := by
  let k := M.permutation (q g) i
  have ht := M.large
  have hk : Nontrivial (K k) := (M.coord k).symm.injective.nontrivial
  apply h.unique_row hk
  intro x hx
  let y := MulAut.conjNormal g⁻¹ x
  have he : MulAut.conjNormal g y = x := by
    unfold y
    rw [map_inv,MulAut.apply_inv_self]
  obtain ⟨f,hf⟩ := h.entry_transport M g i k rfl
  have hz := hl.conjugate g y i j hij
  rw [he,h.clip_entry,hx,map_one,h.clip_entry] at hz
  have hi : h.entry i y = 1 := by
    apply h.injective i
    rw [map_one]
    have hz' := hz.symm
    rw [mul_inv_eq_one,mul_eq_left] at hz'
    exact hz'
  change h.entry k x = 1
  rw [← he,hf,hi,map_one]

omit [DecidableEq H] [∀ i, Finite (K i)] in
include hl in
theorem slot_action (g : H) (i : I) :
    L.slots g (some i) = some (M.permutation (q g) i) := by
  cases hij : L.slots g (some i) with
  | none => exact (Option.some_ne_none i ((L.slots g).injective (hij.trans (L.fixed g).symm))).elim
  | some j => rw [h.slot_destination M hl g i j hij]

variable [Fintype I] (hp : Surjective π)

include hl in
theorem motion_rows (g : H) (i j : I) (hij : L.slots g (some i) = some j) :
    (h.motion ha M (h.mark_le ha) C.rowNumber hp).rows (C.top g) (C.rowNumber i) =
      C.rowNumber j := by
  change C.rowNumber.permCongr (M.rows hp (C.top g)) (C.rowNumber i) = _
  rw [Equiv.permCongr_apply,C.rowNumber.symm_apply_apply,h.top,MonoidHom.comp_apply,M.rows_apply]
  exact congrArg C.rowNumber (h.slot_destination M hl g i j hij)

include hl in
theorem motion_marks (g : H) (i j : I) (hij : L.slots g (some i) = some j)
    (z : Fin (h.markWidth ha)) :
    (h.motion ha M (h.mark_le ha) C.rowNumber hp).marks (q g)
      (Wreath.blockLetters C.rowNumber _ (i,z)) =
    Wreath.blockLetters C.rowNumber _ (j,
      ((h.rowAction ha M).pass g i j (h.slot_destination M hl g i j hij)).stretch
        (h.mark_le ha j) z) := by
  exact (h.letters_apply ha M (h.mark_le ha) C.rowNumber g i z).trans
    (congrArg (Wreath.blockLetters C.rowNumber _)
      ((h.rowAction ha M).translate_apply _ g i j (h.slot_destination M hl g i j hij) z))

end Valid
end GI.Abelian.Preliminary.Cover.Chart

