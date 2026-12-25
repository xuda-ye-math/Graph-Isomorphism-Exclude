module

public import GIMachine.First.Affine.Engine

@[expose] public section

/-!
# Data for conjugation on a single simple factor

A job specifies the chief step in the original permutation group.
Its seed determines an ordered orbit of factors. The local action of
a transporter that fixes the first factor is the restriction of the
conjugation action on the section.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart

open Formula GI.Tables GI.Tables.Fixed

structure Job where
  d : ℕ
  hd : 5 ≤ d
  x : ImageTask d 10
  B : Node x
  U : Node x
  step : Radical.Step B U

namespace Job

variable (z : Job)

abbrev w := z.step.context.seed

def Small (a : ℕ) : Prop :=
  z.w.order ≤ (Scales.mk z.d).P ^ Simple.sparseExponent a 0

theorem has_index (g : z.x.P) : ∃ i : z.w.Index, z.w.moved (z.w.pos i) = z.w.moved g := by
  obtain ⟨r,hr,he⟩ := z.w.covers.2 g
  obtain ⟨i,rfl⟩ := List.get_of_mem hr
  exact ⟨i,he⟩

def index (g : z.x.P) : z.w.Index := (z.has_index g).choose

theorem index_eq (g : z.x.P) : z.w.moved (z.w.pos (z.index g)) = z.w.moved g :=
  (z.has_index g).choose_spec

def turn (g : z.x.P) (hf : z.w.moved g = z.w.T) : MulAut z.w.T :=
  ((z.step.context.shift g).subgroupMap z.w.T).trans (MulEquiv.subgroupCongr hf)

theorem turn_val (g : z.x.P) (hf : z.w.moved g = z.w.T) (t : z.w.T) :
    (z.turn g hf t).val = z.step.context.shift g t.val := rfl

def numbered (g : z.x.P) (hf : z.w.moved g = z.w.T) : Equiv.Perm (Fin z.w.order) :=
  z.w.number.permCongr (z.turn g hf).toEquiv

end Job

structure Input {α : Type} (Γ : Context α) (z : α → Job) : Prop where
  data : Data Γ (fun i => (z i).x)
  lower : Image.Given Γ (fun i => (z i).x) (fun i => (z i).B)
  upper : Image.Given Γ (fun i => (z i).x) (fun i => (z i).U)

structure Seeded {α : Type} (Γ : Context α) (z : α → Job) : Prop extends Input Γ z where
  marker : Scan.Table Γ (fun i => (z i).w.g.val.val)
  root : Image.Visible Γ (fun i => (z i).x) (fun i => (z i).w.gens.map (z i).U.group.subtype)

end GI.RAM.First.Affine.Chart
