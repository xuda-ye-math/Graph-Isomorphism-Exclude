module

public import GIMachine.Quartic.Affine.Nonprincipal.Roots

@[expose] public section

/-!
# RAM order test and traversal of an affine factor

The denominator and factor are never counted by enumerating the
ambient subgroup. A capped orbit traversal compares representatives
using membership in the silent denominator.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed.Input

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.First.Affine.Chart.Seed Regular

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (i : ∀ a, (w a).Index)
    (hl : PermList Γ (fun a => ((w a).factorGens (i a)).map (u a)))

include h in
omit [∀ a, DecidableEq (P a)] in
theorem compare :
    GI.RAM.First.Affine.Chart.Seed.Matches Γ (fun a => Regular.action (w a) (i a)) (fun _ => 1)
      (fun a => (u a).comp ((w a).lift (i a)).subtype) := by
  intro β Δ e r hr g t ha hb
  have size := h.degree.pull e r hr
  have low : PermList Δ (fun z => (w (e z)).lower.gens.map (u (e z))) :=
    Word.pull h.lo e r hr
  have diff := ha.mul (hb.inv size) size
  apply (low.member diff size).congr
  intro z
  exact congrArg bit (propext (Regular.same (w (e z)) (i (e z))
    (u (e z)) (h.view (e z)).some.faithful (g z) (t z)))

include hl in
theorem lifts :
    PermList Γ (fun a => ((w a).liftedGenerators (i a)).map
      ((u a).comp ((w a).lift (i a)).subtype)) := by
  apply Word.congr hl
  intro a
  apply congrArg (Codec.permutation (m a)).list.put
  dsimp only
  rw [Job.Seed.liftedGenerators,asMembers,List.map_map]
  exact (List.attach_map_val (l := (w a).factorGens (i a)) (f := u a)).symm

include h hl

theorem representatives (ho : Num Γ (fun a => (w a).order (i a))) :
    PermList Γ (fun a => (Regular.roots (w a) (i a)).map
      ((u a).comp ((w a).lift (i a)).subtype)) := by
  let : ∀ a, DecidableEq ((w a).image (i a)) := fun a => (w a).imageEq (i a)
  exact stages (X := fun a => ↥((w a).image (i a))) (G := fun a => ↥((w a).lift (i a)))
    (fun a => Regular.action (w a) (i a)) (fun _ => 1)
    (fun a => (u a).comp ((w a).lift (i a)).subtype)
    (fun a => (w a).liftedGenerators (i a)) h.degree ho (lifts i hl)
    (fun a => (Regular.size (w a) (i a)).le) (h.compare i)

variable {b : α → ℕ} (hb : Num Γ b)
include hb

theorem capped_count :
    Num Γ (fun a => (Regular.bounded (w a) (i a) (b a)).length) := by
  let : ∀ a, DecidableEq ((w a).image (i a)) := fun a => (w a).imageEq (i a)
  have hw := limited_word (X := fun a => ↥((w a).image (i a)))
    (G := fun a => ↥((w a).lift (i a)))
    (fun a => Regular.action (w a) (i a)) (fun _ => 1)
    (fun a => (u a).comp ((w a).lift (i a)).subtype)
    (fun a => (w a).liftedGenerators (i a)) h.degree hb hb (lifts i hl) (h.compare i)
  exact hw.count.congr (fun _ => List.length_map _)

theorem order_test :
    Num Γ (fun a => bit ((w a).order (i a) ≤ b a)) := by
  apply (bit_not (bit_isZero (h.capped_count i hl hb))).congr
  intro a
  exact congrArg bit (propext (Regular.enough (w a) (i a) (b a)))

theorem order (hs : ∀ a, (w a).order (i a) ≤ b a) :
    Num Γ (fun a => (w a).order (i a)) :=
  (h.capped_count i hl hb).congr fun a => Regular.bounded_size (w a) (i a) (b a) (hs a)

end GI.RAM.First.Quartic.Inflation.Affine.Seed.Input
