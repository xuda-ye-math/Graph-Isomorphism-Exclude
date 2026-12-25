module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Images

@[expose] public section

/-!
# Addresses in mapped lists

The source list and the target list use the same positions. A unique
target determines a unique source on the representative list, even
when the map on the whole group is not injective.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral.At

open Formula First First.Image GI.Faithful GI.Vector.Coordinates.Decompose.Effective

variable {α : Type} {Γ : Context α} {m : α → ℕ} {X Y : α → Type}
    {xs : ∀ i, List (X i)} {ys : ∀ i, List (Y i)}
    {a : ∀ i, X i} {b : ∀ i, Y i} {f : ∀ i, X i → Y i}

theorem congr (h : At Γ xs a) {t : ∀ i, X i} (e : ∀ i, a i = t i) : At Γ xs t := by
  rw [← funext e]
  exact h

theorem readPerm (h : At Γ xs a) (u : ∀ i, X i → Perm (m i))
    (hm : Num Γ m) (hw : PermList Γ (fun i => (xs i).map (u i))) :
    Scan.Table Γ (fun i => u i (a i)) := by
  obtain ⟨k,hk,eq⟩ := h
  apply Word.congr (Atom.Probe.get (l := xs) (f := u) hw hm (i := k) hk)
  intro i
  exact congrArg (fun s => (Codec.permutation (m i)).put (u i s)) (eq i)

theorem throughMap (h : At Γ xs a) (eq : ∀ i, ys i = (xs i).map (f i))
    (he : ∀ i, f i (a i) = b i) : At Γ ys b := by
  obtain ⟨k,hk,hk'⟩ := h
  let j := fun i => (k i).cast ((List.length_map (f i)).symm.trans (congrArg List.length (eq i).symm))
  refine ⟨j,hk,fun i => ?_⟩
  rw [List.get_eq_getElem]
  simp only [j,Fin.val_cast,eq,List.getElem_map,← List.get_eq_getElem,hk',he]

theorem fromMap (h : At Γ ys b) (eq : ∀ i, ys i = (xs i).map (f i))
    (uniq : ∀ i, (ys i).Nodup) (mem : ∀ i, a i ∈ xs i) (he : ∀ i, f i (a i) = b i) :
    At Γ xs a := by
  obtain ⟨k,hk,hk'⟩ := h
  let j := fun i => (k i).cast ((congrArg List.length (eq i)).trans (List.length_map (f i)))
  refine ⟨j,hk,fun i => ?_⟩
  have hn : ((xs i).map (f i)).Nodup := by rw [← eq]; exact uniq i
  apply List.inj_on_of_nodup_map hn (List.get_mem _ _) (mem i)
  rw [he,← hk' i]
  simp only [j,List.get_eq_getElem,Fin.val_cast,eq,List.getElem_map]

theorem locateMap (eq : ∀ i, ys i = (xs i).map (f i))
    (ord : ∀ i, Listing (ys i)) (len : Num Γ (fun i => (xs i).length))
    (test : Num (Γ.bindFin fun i => (xs i).length)
      (fun z => bit (f z.1 ((xs z.1).get z.2) = b z.1))) : At Γ ys b := by
  let k := fun i => (ord i).rank (b i)
  let j := fun i => (k i).cast ((congrArg List.length (eq i)).trans (List.length_map (f i)))
  refine ⟨k,?_,fun i => (ord i).get_rank _⟩
  apply GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.locate len j
  apply test.congr
  intro z
  let y := (z.2).cast ((List.length_map (f z.1)).symm.trans (congrArg List.length (eq z.1).symm))
  have e : f z.1 ((xs z.1).get z.2) = (ys z.1).get y := by
    simp only [y,List.get_eq_getElem,Fin.val_cast,eq,List.getElem_map]
  apply congrArg bit
  apply propext
  refine (congrArg (· = b z.1) e).to_iff.trans ((ord z.1).rank.symm_apply_eq.trans ?_)
  rw [Fin.ext_iff,Fin.ext_iff]
  rfl

end GI.RAM.Quartic.Spectral.At

