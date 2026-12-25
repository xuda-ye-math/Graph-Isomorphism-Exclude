module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.First

@[expose] public section

/-!
# The correction search above one kernel conjugate

Moving the starting point of a label orbit amounts to multiplying
the two compared representatives on the left. This permits the same
comparison procedure in every candidate scan.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

variable {α β : Type} {Γ : Formula.Context α} {L : α → Labels}

namespace Numbered

variable (h : Numbered Γ L)
include h

theorem shift (a : ∀ i, (L i).H) (ha : Scan.Table Γ (fun i => (L i).u (a i))) :
    Seed.Matches Γ (fun i => (L i).ρ) (fun i => (L i).point (a i)) (fun i => (L i).u) := by
  intro β Δ e r he g k hg hk
  have hn := h.degree.pull (Δ := Δ) e r he
  have ht : Scan.Table Δ (fun z => (L (e z)).u (a (e z))) := Word.pull ha e r he
  apply (h.same Δ e r he (fun z => a (e z) * g z) (fun z => a (e z) * k z)
    (table_mul (fun z => (L (e z)).u) _ _ hn ht hg)
    (table_mul (fun z => (L (e z)).u) _ _ hn ht hk)).congr
  intro z
  rw [RightAction.act_mul,RightAction.act_mul]

theorem orbit (a : ∀ i, (L i).H) (ha : Scan.Table Γ (fun i => (L i).u (a i)))
    (s : ∀ i, List (L i).H) (hs : PermList Γ (fun i => (s i).map (L i).u)) :
    PermList Γ (fun i => (Sift.orbitReps (L i).ρ ((L i).point (a i)) (s i)).map (L i).u) :=
  Seed.stages (fun i => (L i).ρ) (fun i => (L i).point (a i)) (fun i => (L i).u)
    s h.degree h.size hs (fun _ => Sift.orbitReps_length _ _ _) (h.shift a ha)

theorem contains (g : ∀ i, (L i).H) (hg : Scan.Table Γ (fun i => (L i).u (g i)))
    (s : ∀ i, List (L i).H) (hs : PermList Γ (fun i => (s i).map (L i).u)) :
    Num Γ (fun i => bit (∃ b ∈ s i, (L i).point (g i) = (L i).point b)) := by
  let n := fun i => (s i).length
  have ht := Atom.Probe.entries (l := s) (f := fun i => (L i).u) hs h.degree
  have test := h.same (Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun z => g z.1) (fun z => (s z.1).get z.2) (hg.liftFin n) ht
  apply (LabelScheme.bit_exists (Atom.Probe.count (l := s) (f := fun i => (L i).u) hs)
    (q := fun i j => (L i).point (g i) = (L i).point ((s i).get j)) test).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,(s i).get_mem j,hj⟩
  · rintro ⟨b,hb,he⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hb
    exact ⟨j,he⟩

end Numbered
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

