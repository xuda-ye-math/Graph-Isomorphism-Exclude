module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Advance
public import GIMachine.Quartic.Affine.Inspect.Result
public import GIMachine.Quartic.Affine.Principal.Bits

@[expose] public section

/-!
# Reading interruptions and testing whether the scan grows
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

def report {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (u : M.G →* Perm m) :
    Option M.StrictRestriction → Bits
  | none => [false]
  | some C => true :: Principal.record u C.toRestriction

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}

variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (B : ∀ i, (M i).NormalNode)
    (hb : PermList Γ (fun i => (B i).gens.map (u i)))

include h v hb

theorem reported : Word Γ (fun i => report (u i) (interruption (hs i) (hn i) (B i))) := by
  let : ∀ i, (listGroup (B i).gens).Normal := fun i =>
    (B i).generated.symm ▸ (B i).normal
  apply (Inspect.inspectLayer h v (fun i => (B i).gens) hb hs hn).congr
  intro i
  change Principal.inspectCode (u i) (GI.Vector.Affine.Frame.Chief.inspect (hs i) (hn i) (B i))
    = report (u i) (interruption (hs i) (hn i) (B i))
  unfold interruption
  cases GI.Vector.Affine.Frame.Chief.inspect (hs i) (hn i) (B i) <;> rfl

omit h v hb [∀ i, DecidableEq (P i)] in
theorem noChild (C : ∀ i, Option (M i).StrictRestriction)
    (w : Word Γ (fun i => report (u i) (C i))) :
    Num Γ (fun i => bit (C i = none)) := by
  apply Word.congr (w.iteTop (Num.const Γ 0).ones (Num.const Γ 1).ones)
  intro i
  dsimp only
  cases C i with
  | none => rw [bit_true rfl]; rfl
  | some A => rw [bit_false (Option.some_ne_none A)]; rfl

omit [∀ i, DecidableEq (P i)] in
theorem atEnd : Num Γ (fun i => bit ((B i).group = ⊤)) := by
  apply (h.perms.included hb h.degree).congr
  intro i
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective (v i).faithful,
    (M i).generated,(B i).generated,top_le_iff]

theorem growing : Num Γ (fun i => bit (grows (hs i) (hn i) (B i))) :=
  bit_and (noChild (fun i => interruption (hs i) (hn i) (B i)) (reported h v hs hn B hb))
    (bit_not (atEnd h v B hb))

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
