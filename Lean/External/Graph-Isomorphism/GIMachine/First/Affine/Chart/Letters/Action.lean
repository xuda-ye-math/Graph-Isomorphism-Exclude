module

public import GIMachine.First.Affine.Chart.Letters.Frame

@[expose] public section

/-!
# How automorphisms move the numbered letters

For a triple, membership in the profile at position `i` is the failure
of the fixed point test at `i`. The decoder intertwines that test with
the test on the transported triple. Comparing two profiles therefore
recovers each entry without computing an inverse to recognition.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters.Frame

open GI.Tables.Fixed.Recognition GI.Tables.Label GI.Alternating

variable (F : Frame)

theorem three (t : F.T) : t ∈ F.z.triples ↔ (F.z.recognize t).val.IsThreeCycle := by
  obtain ⟨v, f, h⟩ := F.z.model
  have he : Nat.card (Fin v) = Nat.card (Fin F.z.points.length) := by
    rw [Nat.card_fin, Nat.card_fin, h.degree]
  have ht := map_threeCycle (by rw [Nat.card_fin]; exact (by decide : 7 ≤ 9).trans h.large)
    he (f.symm.trans F.z.recognize) (f F.z.marker) h.cycle
  rw [MulEquiv.trans_apply, f.symm_apply_apply] at ht
  exact (F.z.spec F.z.recognize F.z.size.1 F.z.size.2 ht).2 t

theorem profile (t : F.T) (i : F.z.Index) :
    t ∈ F.z.points.get i ↔ t ∈ F.z.triples ∧ (F.z.recognize t).val i ≠ i := by
  obtain ⟨v, f, h⟩ := F.z.model
  obtain ⟨x, hx⟩ := (h.represented _).mp (F.z.points.get_mem i)
  have hm : F.z.points.get ((F.z.recognize t).val i) =
      F.z.profile f (Sample.image f t x) := by
    change F.z.points.get (F.z.number _ (F.z.closed t i)) = _
    rw [F.z.at_number, ← hx, h.transported]
  have hf : (F.z.recognize t).val i = i ↔ Sample.image f t x = x := by
    rw [← F.z.nodup.injective_get.eq_iff, hm, ← hx, h.distinguish.eq_iff]
  rw [← hx, Sample.profile, Finset.mem_filter, List.mem_toFinset, Equiv.Perm.mem_support, ne_eq, ne_eq, hf]

variable (u : MulAut F.T)

theorem map_triple (t : F.T) (ht : t ∈ F.z.triples) : u t ∈ F.z.triples := by
  let e := F.z.recognize
  have hv : 7 ≤ Nat.card (Fin F.z.points.length) := by
    rw [Nat.card_fin]
    exact (by decide : 7 ≤ 9).trans F.z.size.1
  have m := map_threeCycle hv rfl ((e.symm.trans u).trans e) (e t) ((F.three t).mp ht)
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, e.symm_apply_apply] at m
  exact (F.three (u t)).mpr m

theorem transported (t : F.T) (ht : t ∈ F.z.triples) (i : F.z.Index) :
    t ∈ F.z.points.get i ↔ u t ∈ F.z.points.get (F.perm u i) := by
  rw [F.profile, F.profile, and_iff_right ht, and_iff_right (F.map_triple u t ht)]
  apply not_congr
  have hd : (F.perm u).altCongrHom =
      (F.z.recognize.symm.trans u).trans F.z.recognize := by
    rw [← conjugation_eq]
    exact Decode.right ((by decide : 7 ≤ 9).trans F.z.size.1) _
  have h := of_relabel (F.perm u) i (F.z.recognize t)
  rw [hd, MulEquiv.trans_apply, MulEquiv.trans_apply, F.z.recognize.symm_apply_apply] at h
  exact h

theorem agrees (i j : F.z.Index) :
    (∀ t ∈ F.z.triples, t ∈ F.z.points.get i ↔ u t ∈ F.z.points.get j) ↔ F.perm u i = j := by
  refine ⟨fun h => F.z.nodup.injective_get ?_, fun e t ht => e ▸ F.transported u t ht i⟩
  ext t
  by_cases ht : t ∈ F.z.triples
  · have ha := F.map_triple u.symm t ht
    have he := (F.transported u _ ha i).symm.trans (h _ ha)
    rwa [u.apply_symm_apply] at he
  simp only [F.profile, ht, false_and]

theorem inner (t : F.T) : F.perm (MulAut.conj t) = (F.z.recognize t).val := by
  let e := F.z.recognize
  have he : (e.symm.trans (MulAut.conj t)).trans e = MulAut.conjNormal (e t).val := by
    apply MulEquiv.ext
    intro a
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulAut.conj_apply, map_mul, map_mul,
      map_inv, e.apply_symm_apply]
    rfl
  unfold perm
  rw [he, Decode.decode_conj]

end GI.RAM.First.Affine.Chart.Letters.Frame
