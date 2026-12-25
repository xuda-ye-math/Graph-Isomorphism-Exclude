module

public import GIMachine.First.Affine.Chart.Letters.Decode

@[expose] public section

/-!
# Comparing two independently numbered alphabets

An isomorphism of the recognized factors sends three-cycles to
three-cycles. Compare the source profile with the transported target
profile by scanning the source cycle list. This determines the exact
letter even when the two lists and markers use different numberings.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image GI.Tables.Fixed.Recognition GI.Alternating

namespace Frame

variable (F H : Frame) (u : F.T ≃* H.T) (w : F.z.Index ≃ H.z.Index)
    (hw : w.altCongrHom = (F.z.recognize.symm.trans u).trans H.z.recognize)

include w in
theorem map_across (t : F.T) (ht : t ∈ F.z.triples) : u t ∈ H.z.triples := by
  have hv : 7 ≤ Nat.card (Fin F.z.points.length) := by
    rw [Nat.card_fin]
    exact (by decide : 7 ≤ 9).trans F.z.size.1
  have h := map_threeCycle hv (Nat.card_congr w)
    ((F.z.recognize.symm.trans u).trans H.z.recognize) (F.z.recognize t) ((F.three t).mp ht)
  rw [MulEquiv.trans_apply,MulEquiv.trans_apply,F.z.recognize.symm_apply_apply] at h
  exact (H.three _).mpr h

include hw

theorem transported_across (t : F.T) (ht : t ∈ F.z.triples) (i : F.z.Index) :
    t ∈ F.z.points.get i ↔ u t ∈ H.z.points.get (w i) := by
  rw [F.profile,H.profile,and_iff_right ht,and_iff_right (F.map_across H u w _ ht)]
  apply not_congr
  have h := of_relabel w i (F.z.recognize t)
  rw [hw,MulEquiv.trans_apply,MulEquiv.trans_apply,F.z.recognize.symm_apply_apply] at h
  exact h

theorem agrees_across (i : F.z.Index) (j : H.z.Index) :
    (∀ t ∈ F.z.triples, t ∈ F.z.points.get i ↔ u t ∈ H.z.points.get j) ↔ w i = j := by
  refine ⟨fun h => ?_,fun e t ht => e ▸ F.transported_across H u w hw t ht i⟩
  obtain ⟨k,rfl⟩ := w.surjective j
  apply congrArg w
  apply F.z.nodup.injective_get
  ext t
  by_cases ht : t ∈ F.z.triples
  · exact (h t ht).trans (F.transported_across H u w hw t ht k).symm
  simp only [F.profile,ht,false_and]

theorem test_across (v : F.A → H.A) (proj : ∀ g, H.π (v g) = u (F.π g))
    (i : F.z.Index) (j : H.z.Index) :
    (∀ t ∈ F.cycles, F.tracks (F.entry i) t ↔ H.tracks (H.entry j) (v t)) ↔ w i = j := by
  rw [← F.agrees_across H u w hw,← F.cycles_map,List.forall_mem_map]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have hu := F.map_across H u w (F.π t) (by rw [← F.cycles_map]; exact List.mem_map_of_mem ht)
  rw [← F.entry_eq i,← H.entry_eq j,F.mem_point _ t ht]
  rw [point,Sample.point,Finset.mem_filter,List.mem_toFinset,and_iff_right hu,← proj]
  rfl

end Frame

variable {α : Type} {Γ : Context α} {F H : α → Frame}

def Across (Γ : Context α) (F H : α → Frame) (v : ∀ a, (F a).A → (H a).A) : Prop :=
  ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i z, Δ.val (r i) z = Γ.val i (e z)) →
    ∀ g : ∀ z, (F (e z)).A, Visible Δ (fun z => F (e z)) g →
    Visible Δ (fun z => H (e z)) (fun z => v (e z) (g z))

theorem Across.liftFin {v : ∀ a, (F a).A → (H a).A} (h : Across Γ F H v) (n : α → ℕ) :
    Across (Γ.bindFin n) (fun z => F z.1) (fun z => H z.1) (fun z => v z.1) := by
  intro β Δ e r hr g hg
  exact h Δ (fun z => (e z).1) (fun i => r (some i)) (fun i z => hr (some i) z) g hg

namespace Ready

variable (h : Ready Γ F) (k : Ready Γ H)
    (u : ∀ a, (F a).T ≃* (H a).T) (w : ∀ a, (F a).z.Index ≃ (H a).z.Index)
    (hw : ∀ a, (w a).altCongrHom =
      ((F a).z.recognize.symm.trans (u a)).trans (H a).z.recognize)
    (v : ∀ a, (F a).A → (H a).A)
    (proj : ∀ a g, (H a).π (v a g) = u a ((F a).π g)) (hv : Across Γ F H v)

include h k hw proj hv

theorem position_across (i : ∀ a, (F a).z.Index) (j : ∀ a, (H a).z.Index)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (w a (i a) = j a)) := by
  let n := fun a => (F a).cycles.length
  have ht := hv (Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun z => (F z.1).cycles.get z.2) h.cycle
  apply (every (l := fun a => (F a).cycles) (p := fun a t =>
    (F a).tracks ((F a).entry (i a)) t ↔ (H a).tracks ((H a).entry (j a)) (v a t)) h.length
    (equivalent ((h.liftFin n).tracks ((h.entry (i := i) hi).liftFin n) h.cycle)
      ((k.liftFin n).tracks ((k.entry (i := j) hj).liftFin n) ht))).congr
  intro a
  rw [(F a).test_across _ _ _ (hw a) _ (proj a)]

theorem image_across (i : ∀ a, (F a).z.Index) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => (w a (i a)).val) := by
  let n := fun a => (H a).z.points.length
  have p := (h.liftFin n).position_across (k.liftFin n) (fun z => u z.1) (fun z => w z.1)
    (fun z => hw z.1) (fun z => v z.1) (fun z => proj z.1) (hv.liftFin n)
    (fun z => i z.1) Sigma.snd (hi.liftFin n) (Num.finIndex Γ n)
  apply firstFin k.count (p := fun a j => w a (i a) = j)
    p (fun a => w a (i a)) (fun _ => rfl)
  intro a j hj e
  exact hj.ne (congrArg Fin.val e.symm)

end Ready
end GI.RAM.First.Affine.Chart.Letters

end
