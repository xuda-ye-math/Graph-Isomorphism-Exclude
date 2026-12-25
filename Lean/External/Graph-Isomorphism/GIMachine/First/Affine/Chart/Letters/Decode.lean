module

public import GIMachine.First.Affine.Chart.Letters.Action
public import GIMachine.First.Affine.Chart.Letters.Profiles

@[expose] public section

/-!
# The decoded action on the recovered letters

The lookup compares two rows of profiles while applying a lift of the
specified automorphism to every triple in the second row. The comparison
has exactly one matching position. For an inner automorphism the same
program computes the natural action of the given group element.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image GI.Tables.Fixed.Recognition

namespace Frame

variable (F : Frame)

theorem test_iff (u : MulAut F.T) (v : F.A → F.A)
    (proj : ∀ g, F.π (v g) = u (F.π g)) (i j : F.z.Index) :
    F.test v (F.entry i) (F.entry j) ↔ F.perm u i = j := by
  rw [← F.agrees, ← F.cycles_map, List.forall_mem_map, test]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  have hu := F.map_triple u (F.π t) (by rw [← F.cycles_map]; exact List.mem_map_of_mem ht)
  rw [← F.entry_eq i, ← F.entry_eq j, F.mem_point _ t ht]
  rw [point, Sample.point, Finset.mem_filter, List.mem_toFinset, and_iff_right hu, ← proj]
  rfl

end Frame

variable {α : Type} {Γ : Context α} {F : α → Frame}

def Lifted (Γ : Context α) (F : α → Frame) (v : ∀ a, (F a).A → (F a).A) : Prop :=
  ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i z, Δ.val (r i) z = Γ.val i (e z)) →
    ∀ g : ∀ z, (F (e z)).A, Visible Δ (fun z => F (e z)) g →
    Visible Δ (fun z => F (e z)) (fun z => v (e z) (g z))

theorem Lifted.liftFin {v : ∀ a, (F a).A → (F a).A} (h : Lifted Γ F v) (n : α → ℕ) :
    Lifted (Γ.bindFin n) (fun z => F z.1) (fun z => v z.1) := by
  intro β Δ e r hr g hg
  exact h Δ (fun z => (e z).1) (fun i => r (some i)) (fun i z => hr (some i) z) g hg

namespace Ready

variable (h : Ready Γ F) (u : ∀ a, MulAut (F a).T) (v : ∀ a, (F a).A → (F a).A)
    (proj : ∀ a g, (F a).π (v a g) = u a ((F a).π g)) (hv : Lifted Γ F v)

include h proj hv in
theorem position (i j : ∀ a, (F a).z.Index)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit ((F a).perm (u a) (i a) = j a)) := by
  let n := fun a => (F a).cycles.length
  have ht := hv (Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun z => (F z.1).cycles.get z.2) h.cycle
  apply (h.test (h.entry (i := i) hi) (h.entry (i := j) hj) v ht).congr
  intro a
  rw [(F a).test_iff _ _ (proj a)]

include h proj hv in
theorem image (i : ∀ a, (F a).z.Index) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((F a).perm (u a) (i a)).val) := by
  let n := fun a => (F a).z.points.length
  have p := (h.liftFin n).position (fun z => u z.1) (fun z => v z.1)
    (fun z => proj z.1) (hv.liftFin n) (fun z => i z.1) Sigma.snd
    (hi.liftFin n) (Num.finIndex Γ n)
  apply firstFin h.count (p := fun a j => (F a).perm (u a) (i a) = j)
    p (fun a => (F a).perm (u a) (i a)) (fun _ => rfl)
  intro a j hj e
  exact hj.ne (congrArg Fin.val e.symm)

include h proj hv in
theorem decode : Scan.Table Γ (fun a => (F a).perm (u a)) := by
  let n := fun a => (F a).z.points.length
  exact Scan.table h.count ((h.liftFin n).image (fun z => u z.1) (fun z => v z.1)
    (fun z => proj z.1) (hv.liftFin n) Sigma.snd (Num.finIndex Γ n))

include h in
theorem natural {g : ∀ a, (F a).A} (hg : Visible Γ F g) :
    Scan.Table Γ (fun a => ((F a).z.recognize ((F a).π (g a))).val) := by
  let w := fun a => MulAut.conj ((F a).π (g a))
  let t := fun a x => g a * x * (g a)⁻¹
  have lift : Lifted Γ F t := by
    intro β Δ e r hr y hy
    have m := h.pull (Δ := Δ) e r hr
    have x : Visible Δ (fun z => F (e z)) (fun z => g (e z)) := Word.pull hg e r hr
    exact m.mul (m.mul x hy) (m.inv x)
  have he : ∀ a x, (F a).π (t a x) = w a ((F a).π x) := by
    intro a x
    simp only [t, w, map_mul, map_inv, MulAut.conj_apply]
  apply Word.congr (h.decode w t he lift)
  intro a
  simp only [w, Frame.inner]

end Ready

end GI.RAM.First.Affine.Chart.Letters
