module

public import GIMachine.Quartic.Affine.Induced.Rows
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Pivot

@[expose] public section

/-!
# Row permutation and local transporter

The unique target of an induced row is found by testing its parent
coset against each representative. The image of the corresponding
local transporter is then a product in the parent numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.Position.Batches
open GI.RAM.Quartic GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {r : ∀ a, (M a).Restriction}

private theorem moves {q b : ℕ} [Fact q.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {N : GI.Vector.Affine.Frame.{0,0,0} q Y b} (s : N.Restriction)
    (i j : s.Row) (g : N.G) : s.name (s.rep j) = s.name (s.rep i * g) ↔
    j.val = (s.outer.act i g).val := by
  have he := (s.name_eq _ _).mpr (s.move i g)
  rw [he,s.rep_eq,s.rep_eq,s.number.symm.injective.eq_iff,Fin.val_inj]

variable (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (hr : Principal.Recorded Γ u r)

include h v hr

theorem outer_index (i : ∀ a, (r a).Row) (hi : Num Γ (fun a => (i a).val))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Num Γ (fun a => ((r a).outer.act (i a) (g a)).val) := by
  let n := fun a => (r a).reps.length
  have hx : Scan.Table Γ (fun a => u a ((r a).rep (i a) * g a)) := by
    exact Word.congr ((rep h v hr i hi).mul hg h.degree) fun a =>
      congrArg (Codec.permutation _).put (map_mul (u a) _ _).symm
  have hy := Atom.Probe.entries (l := fun a => (r a).reps) (f := fun a => u a)
    (representatives h v hr) h.degree
  apply Solvable.uniqueValue (count h v hr) (fun a => ((r a).outer.act (i a) (g a)).isLt)
  have test := coset_tests h v hr (Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun z => (r z.1).rep z.2) (fun z => (r z.1).rep (i z.1) * g z.1) hy (hx.liftFin n)
  exact test.congr fun z => congrArg bit (propext (moves (r z.1) (i z.1) z.2 (g z.1)))

theorem outer (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Scan.Table Γ (fun a => (r a).outer.toPerm (g a)) := by
  let n := fun a => (r a).reps.length
  have he : Scan.Table Γ (fun a => ((r a).outer.toPerm (g a))⁻¹) := by
    apply Scan.table (count h v hr)
    apply (outer_index (h.liftFin n) (fun z => v z.1) (hr.liftFin n)
      Sigma.snd (Num.finIndex Γ n) (fun z => g z.1) (hg.liftFin n)).congr
    intro z
    exact congrArg Fin.val ((r z.1).outer.inv_toPerm_apply (g z.1) z.2).symm
  exact Word.congr (he.inv (count h v hr)) fun a => congrArg (Codec.permutation _).put (inv_inv _)

theorem route (i : ∀ a, (r a).Row) (hi : Num Γ (fun a => (i a).val))
    (g : ∀ a, (M a).G) (hg : Scan.Table Γ (fun a => u a (g a))) :
    Scan.Table Γ (fun a => ((u a).comp (r a).embed) ((r a).route (i a) (g a))) := by
  let j := fun a => (r a).outer.act (i a) (g a)
  have ht := rep h v hr j (outer_index h v hr i hi g hg)
  apply Word.congr (((rep h v hr i hi).mul hg h.degree).mul (ht.inv h.degree) h.degree)
  intro a
  simp only [j,MonoidHom.comp_apply,Frame.Restriction.route_eq,map_mul,map_inv]

end GI.RAM.First.Quartic.Inflation.Affine.Induced
