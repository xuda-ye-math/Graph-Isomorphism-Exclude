module

public import GIMachine.Quartic.Affine.Seed.Routes
public import GIMachine.Quartic.Solvable.Evaluate.Affine

@[expose] public section

/-!
# Ambient representatives of local affine points

A local source is the displacement of the inverse row representative.
After a loop, the source is the displacement of the product, even
when the ambient module has a nonzero global translation part.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} {x : Job M}
    (w : x.Seed)

abbrev Origin := w.label 1
abbrev Loop := w.labels.stabilizer (Origin w)

def offset (j : w.Row) (g : Loop w) :=
  x.f ((w.pos (w.index.symm j))⁻¹ * g.val)

def aim (k : w.Row) :=
  let t := (w.pos (w.index.symm k))⁻¹
  M.action.act t x.target + x.f t

theorem source_eq (j : w.Row) (g : Loop w) :
    (w.localAction (Origin w)).act (w.source (Origin w) (w.index.symm j)) g =
      (w.system.window (Origin w)).mkQ (offset w j g) := by
  unfold Job.Seed.source Job.Seed.back Origin
  rw [position_send]
  change (w.system.localLinear _).act g ((w.system.window _).mkQ
    (M.action.act _ 0 + x.f _)) + (w.system.window _).mkQ (x.f g.val) = _
  rw [map_zero,zero_add,offset,x.cocycle,map_add]
  rfl

theorem target_eq (k : w.Row) :
    w.target (Origin w) (w.index.symm k) =
      (w.system.window (Origin w)).mkQ (aim w k) := by
  unfold Job.Seed.target Job.Seed.back Origin
  rw [position_send]
  rfl

end One

namespace Input

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    (h : Input Γ u x w) (hx : Data Γ u x)

include h hx

theorem offsetWord (j : ∀ a, (w a).Row) (hj : Num Γ (fun a => (j a).val))
    (g : ∀ a, Loop (w a)) (hg : Scan.Table Γ (fun a => u a (g a).val)) :
    Word Γ (fun a => Elimination.row (M a).coords.tests (offset (w a) (j a) (g a))) := by
  let r := fun a => ((w a).pos ((w a).index.symm (j a)))⁻¹ * (g a).val
  have hr : Scan.Table Γ (fun a => u a (r a)) := by
    apply Word.congr (((h.position j hj).inv h.degree).mul hg h.degree)
    intro a
    simp only [r,map_mul,map_inv]
  exact (hx.evaluate (fun a => (h.view a).some.faithful) r hr).2

theorem aimWord (k : ∀ a, (w a).Row) (hk : Num Γ (fun a => (k a).val)) :
    Word Γ (fun a => Elimination.row (M a).coords.tests (aim (w a) (k a))) := by
  let t := fun a => ((w a).pos ((w a).index.symm (k a)))⁻¹
  have ht : Scan.Table Γ (fun a => u a (t a)) := by
    apply Word.congr ((h.position k hk).inv h.degree)
    intro a
    simp only [t,map_inv]
  obtain ⟨hm,hr⟩ := hx.evaluate (fun a => (h.view a).some.faithful) t ht
  have hy := Operators.eval (fun a => (M a).coords) (fun a => (M a).coords.tests)
    (fun a => (M a).action.act (t a)) (fun a => (x a).target)
    hx.prime hx.width hx.width hx.basis hm hx.target
  have hb : Word Γ (fun a => Elimination.row (M a).coords.tests ((x a).f (t a))) := hr
  apply (Elimination.sub_row hx.prime hy (Elimination.neg_row hx.prime hb)).congr
  intro a
  rw [sub_neg_eq_add]
  rfl

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
