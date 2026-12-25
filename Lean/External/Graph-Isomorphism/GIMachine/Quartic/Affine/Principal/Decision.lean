module

public import GIMachine.Quartic.Affine.Principal.Classify
public import GIMachine.Quartic.Affine.Principal.Walk
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Exact controlled dispatch of the first active layer

Once the center is inspected, the two leading bits of the result
select the next program. Only the nonscalar branch runs the search.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (u : M.G →* Perm m)
    (K B : M.NormalNode) (t : B.Head)
    (hs : M.action.Simple) (hn : 0 < M.dimension)

theorem decision_eq (hb : B.group ≤ M.Scalars) (hu : t.upper.group ≤ K.group)
    (ha : ¬ t.upper.group ≤ M.Scalars) [(listGroup t.upper.gens).Normal] :
    layerCode u (Frame.inspectActive K B hb t hu ha hs hn) =
      let z := inspectCode u (M.inspectLayer t.upper.gens hs hn)
      if z.headD false then false :: z else activeCode u B t := by
  rw [Frame.inspectActive]
  dsimp only
  split
  · next _ he => rw [he]; rfl
  · next _ he =>
    rw [he]
    exact active_eq u K B t hb hu ha _

omit [DecidableEq P] in
theorem scalar_eq : M.adjointFrame.linearTest K.gens = true ↔ K.group ≤ M.Scalars :=
  (M.scalar_test _).trans (by rw [K.generated])

theorem quiet (hk : K.group ≤ M.Scalars) :
    layerCode u (Frame.findLayer K hs hn).answer = [false,false] := by
  rw [Frame.findLayer,dite_eq_left ((scalar_eq K).mpr hk)]
  rfl

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (ins : Inspects) (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (K : ∀ a, (M a).NormalNode)
    (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension)

include ins h v

theorem inspected (B : ∀ a, (M a).NormalNode) (t : ∀ a, (B a).Head)
    (hb : ∀ a, (B a).group ≤ (M a).Scalars)
    (hu : ∀ a, (t a).upper.group ≤ (K a).group)
    (ha : ∀ a, ¬ (t a).upper.group ≤ (M a).Scalars)
    (hl : PermList Γ (fun a => (B a).gens.map (u a)))
    (hr : PermList Γ (fun a => (t a).upper.gens.map (u a)))
    (hg : Scan.Table Γ (fun a => u a (t a).seed)) :
    Word Γ (fun a => layerCode (u a) (Frame.inspectActive (K a) (B a) (hb a)
      (t a) (hu a) (ha a) (hs a) (hn a))) := by
  let : ∀ a, (listGroup (t a).upper.gens).Normal :=
    fun a => (t a).upper.generated.symm ▸ (t a).upper.normal
  have hw := ins h v (fun a => (t a).upper.gens) hr hs hn
  have hy := active_word v h B t hl hr hg
  apply (hw.iteTop ((Word.bit Γ false).append hw) hy).congr
  intro a
  exact (decision_eq (u a) (K a) (B a) (t a) (hs a) (hn a) (hb a) (hu a) (ha a)).symm

theorem loud (hk : ∀ a, ¬ (K a).group ≤ (M a).Scalars)
    (hK : PermList Γ (fun a => (K a).gens.map (u a))) :
    Word Γ (fun a => layerCode (u a) (Frame.findLayer (K a) (hs a) (hn a)).answer) := by
  let c := fun a => Cursor.last (K a) (hk a)
  let t := fun a => Cursor.head (K a) (hk a) (c a)
  obtain ⟨hl,hr,hg⟩ := Cursor.layer evaluates h v K hk hK
  choose ha he using fun a => Cursor.found (K a) (hk a) (hs a) (hn a)
  apply (inspected ins h v K hs hn (fun a => (c a).lower) (fun a => (t a).val)
    (fun a => (c a).silent) (fun a => (t a).property) ha hl hr hg).congr
  intro a
  exact congrArg (layerCode (u a)) (he a).symm

theorem search (hK : PermList Γ (fun a => (K a).gens.map (u a))) :
    Word Γ (fun a => layerCode (u a) (Frame.findLayer (K a) (hs a) (hn a)).answer) := by
  have ht := scalar_num evaluates h (fun a => (v a).faithful) (fun a => (K a).gens) hK
  let small := fun a => (K a).group ≤ (M a).Scalars
  apply cases_word (P := small)
    (ht.congr fun a => congrArg bit (propext (scalar_eq (K a))))
  · exact (Word.const _ [false,false]).congr fun b =>
      (quiet (u b.val) (K b.val) (hs b.val) (hn b.val) b.property).symm
  let e := @Subtype.val α (fun a => ¬ small a)
  exact loud ins (h.reindex e) (fun b => v (e b)) (fun b => K (e b))
    (fun b => hs (e b)) (fun b => hn (e b)) (fun b => b.property) (hK.reindex e)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
