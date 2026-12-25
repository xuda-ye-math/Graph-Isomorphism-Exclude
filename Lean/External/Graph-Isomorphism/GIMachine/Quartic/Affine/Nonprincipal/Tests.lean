module

public import GIMachine.Quartic.Affine.Nonprincipal.Fiber
public import GIMachine.Quartic.Elimination.Lift
public import GIMachine.Quartic.Affine.Principal.Bits
public import GIMachine.First.Affine.Chart.Letters.Last

@[expose] public section

/-!
# Visibility and translation tests on compressed generators

The linear action is compared on the supplied spanning rows. The
cocycle test uses a zero row of the same width as the displacement.
Both tests work even when the spanning rows are redundant.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Affine.Chart.Letters GI.RAM.Quartic

section One

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (M : GI.Vector.Affine.Frame.{0,0,0} p P d)

theorem same_image (g : M.G) :
    imageWord M g = rows M.coords M.coords.gens ↔
    ∀ w ∈ M.coords.gens, M.action.act g w = w := by
  have hi : Function.Injective (rows M.coords) :=
    Codec.nat.list.list.injective.comp (List.map_injective_iff.mpr (values_injective _))
  rw [imageWord,hi.eq_iff,images]
  exact (show _ ↔ M.coords.gens.map (M.action.act g) = M.coords.gens.map id from
    by rw [List.map_id]).trans List.map_inj_left

theorem same_row (y z : M.V) :
    row M.coords y = row M.coords z ↔ y = z :=
  (show Function.Injective (row M.coords) from
    Codec.nat.list.injective.comp (values_injective _)).eq_iff

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a)) (ev : Evaluates)
    (U : ∀ a, Search.Node (M a).G (Fintype.card (P a)))
    (hu : PermList Γ (fun a => (U a).gens.map (u a)))

include h v ev hu

theorem tests :
    Num Γ (fun a => bit ((x a).visible (U a) = none)) ∧
    Num Γ (fun a => bit ((M a).linearTest (U a).gens = true)) := by
  let s := fun a => (U a).gens
  let k := fun a => (s a).length
  have he := ev (M := fun z : Σ a, Fin (k a) => M z.1) (h.liftFin k)
    (fun z => (v z.1).faithful) (fun z => (s z.1).get z.2)
    (Atom.Probe.entries (l := s) (f := fun a => u a) hu h.degree)
  have hk := Atom.Probe.count (l := s) (f := fun a => u a) hu
  constructor
  · have hz : Word Γ (fun a => row (M a).coords 0) :=
      Elimination.zero_row (fun a => (M a).coords.tests) h.width
    apply (every (l := s) (p := fun a g => row (M a).coords ((x a).f g) = row (M a).coords 0)
      hk (Principal.equal_num he.2 (hz.liftFin k))).congr
    intro a
    simp only [same_row, Job.visible, List.find?_eq_none, decide_eq_true_eq, not_not, s]
  have hb : Word Γ (fun a => rows (M a).coords (M a).coords.gens) := h.basis
  apply (every (l := s) (p := fun a g => imageWord (M a) g =
    rows (M a).coords (M a).coords.gens) hk (Principal.equal_num he.1 (hb.liftFin k))).congr
  intro a
  simp only [same_image, GI.Vector.Affine.Frame.linearTest, List.all_eq_true, decide_eq_true_eq, s]

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
