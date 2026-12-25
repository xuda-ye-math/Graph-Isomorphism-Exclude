module

public import GIReduce.Bound.Height.AlignedTables.Visible

@[expose] public section

/-!
# Reading a natural letter in the actual late alphabet

The inner action on each alphabet is the ordinary conjugation
action on its sets of triples. Consequently each letter of an
alternating coordinate has a displayed point with the same stabilizer.
-/

namespace GI.Faithful.Rows.Alphabet

open GI.Tables.Fixed.Recognition

variable {T : Type} [Group T] [DecidableEq T] (a : Alphabet T) {t : ℕ}

theorem letter (ht : 9 ≤ t) (e : T ≃* alternatingGroup (Fin t)) (i : Fin t) :
    ∃ p : a.Index, ∀ w : T, a.perm (MulAut.conj w) p = p ↔ (e w).val i = i := by
  obtain ⟨z,hz,he⟩ := a.large t ht e
  obtain ⟨p,hp⟩ := List.mem_iff_get.mp
    (show z.profile e i ∈ a.points from he.symm ▸ (hz.represented _).mpr ⟨i,rfl⟩)
  refine ⟨p,fun w => ?_⟩
  rw [← a.nodup.injective_get.eq_iff,a.get_perm,hp]
  change Sample.rename w (z.profile e i) = _ ↔ _
  rw [hz.transported,hz.distinguish.eq_iff]
  rfl

end GI.Faithful.Rows.Alphabet

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool)

theorem marked_inner_at (w : F.Total) (a : F.Active b) (i : (F.alphabet a.val).Index) :
    F.marked b w.val ⟨a,i⟩ =
      ⟨a,(F.alphabet a.val).perm (MulAut.conj (F.axisMap a.val w)) i⟩ := by
  change F.shift b w.val ⟨a,i⟩ = _
  refine F.mark_eq b (Subtype.ext (congrArg (fun e : Equiv.Perm F.Axis => e a.val)
    (MonoidHom.mem_ker.mp (F.axes_inner w.property)))) ?_
  ext y
  obtain ⟨v,rfl⟩ := (MulAut.conjNormal w.val : MulAut F.Total).surjective y
  rw [F.signal_shift]
  change F.axisMap a.val v ∈ (F.alphabet a.val).points.get i ↔
    F.axisMap a.val (w*v*w⁻¹) ∈ (F.alphabet a.val).points.get
      ((F.alphabet a.val).perm (MulAut.conj (F.axisMap a.val w)) i)
  rw [map_mul,map_mul,map_inv,Rows.Alphabet.get_perm]
  exact (Finset.mem_map' (MulAut.conj (F.axisMap a.val w)).toEquiv.toEmbedding).symm

theorem inner_letter (a : F.Active b) {t : ℕ} (ht : 9 ≤ t)
    (e : F.Atom a.val ≃* alternatingGroup (Fin t)) (i : Fin t) :
    ∃ l : (F.alphabet a.val).Index, ∀ w : F.Total,
      F.marked b w.val ⟨a,l⟩ = ⟨a,l⟩ ↔ (e (F.axisMap a.val w)).val i = i := by
  obtain ⟨l,hl⟩ := (F.alphabet a.val).letter ht e i
  refine ⟨l,fun w => ?_⟩
  rw [F.marked_inner_at,← hl]
  exact ⟨fun he => eq_of_heq (Sigma.mk.inj he).2,by intro he; rw [he]⟩

end GI.Faithful.Ordinary.Frame
