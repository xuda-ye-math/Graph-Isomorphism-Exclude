module

public import GIMachine.Quartic.Affine.Principal.Record
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# The field restriction packet

The field branch changes only the group. Each new matrix is obtained
by evaluation on the original action. The identity projection reuses
the original basis rows, including dependent generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.RAM.Quartic

namespace Principal

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

theorem members {Y : Type} (l : List M.G) (f : M.G → Y) :
    (M.restrict l).gens.map (fun g => f g.val) = l.map f := by
  change (Transport.asMembers (listGroup l) l rfl).map (fun g : listGroup l => f g.val) = _
  rw [Transport.asMembers,List.map_map]
  exact List.attach_map_val (l := l) (f := f)

theorem restricted_matrices (l : List M.G) :
    matrices (M.restrict l) = Codec.nat.list.list.list.put
      (l.map fun g => (images M g).map (values M.coords)) :=
  congrArg Codec.nat.list.list.list.put (members M l (fun g => (images M g).map (values M.coords)))

end Principal

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem Data.restrict (h : Data Γ u x) (l : ∀ a, List (M a).G)
    (hl : PermList Γ (fun a => (l a).map (u a)))
    (v : ∀ a, Descent.View (M a) (u a)) :
    Data Γ (M := fun a => (M a).restrict (l a))
      (fun a => (u a).comp (listGroup (l a)).subtype)
      (fun a => Principal.zeroJob ((M a).restrict (l a))) := by
  let n := fun a => (l a).length
  have hn := Atom.Probe.count (l := l) (f := fun a => u a) hl
  have hg := Atom.Probe.entries (l := l) (f := fun a => u a) hl h.degree
  have ha := ((h.liftFin n).evaluate (fun z => (v z.1).faithful)
    (fun z => (l z.1).get z.2) hg).1
  have hz := Elimination.zero_row (fun a => (M a).coords.tests) h.width
  refine ⟨h.prime,h.degree,h.width,?_,h.basis,?_,?_,hz⟩
  · exact Word.congr hl fun a => congrArg (Codec.permutation (m a)).list.put
      (Principal.members (M a) (l a) (u a)).symm
  · have hzero := Elimination.map_rows (l := l) (cs := fun a => (M a).coords.tests)
      (fun _ _ => 0) hn (hz.liftFin n)
    apply hzero.congr
    intro a
    exact congrArg (Elimination.rows (M a).coords.tests)
      (Principal.members (M a) (l a) (fun _ => (0 : (M a).V))).symm
  · have hw := collect Codec.nat.list.list l
      (fun a g => (images (M a) g).map (values (M a).coords)) hn ha
    exact hw.congr fun a => (Principal.restricted_matrices (M a) (l a)).symm

namespace Principal

theorem field_record (h : Data Γ u x) (l : ∀ a, List (M a).G)
    (hl : PermList Γ (fun a => (l a).map (u a)))
    (v : ∀ a, Descent.View (M a) (u a))
    {D : ∀ a, Subalgebra (ZMod (p a)) (Module.End (ZMod (p a)) (M a).V)}
    (hd : ∀ a, (M a).action.Normalizes (D a))
    (hL : ∀ a, listGroup (l a) = ((M a).action.fieldAction (hd a)).ker)
    (hS : ∀ a, (l a).length ≤ Fintype.card (P a) ^ 2)
    (hf : ∀ a, IsField (D a))
    (hlt : ∀ a, (M a).action.intertwiners ⊤ < D a)
    (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension) :
    Recorded Γ u (fun a => (Frame.fieldStepOfList (hd a) (l a) (hL a) (hS a)
      (hf a) (hlt a) (hs a) (hn a)).toRestriction) := by
  refine ⟨h.restrict l hl v,?_⟩
  apply h.basis.congr
  intro a
  change _ = Elimination.rows (M a).coords.tests ((M a).coords.gens.map id)
  rw [List.map_id]

end Principal
end GI.RAM.First.Quartic.Inflation.Affine
