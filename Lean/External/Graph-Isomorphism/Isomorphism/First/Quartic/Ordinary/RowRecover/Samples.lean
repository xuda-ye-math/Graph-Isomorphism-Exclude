module

public import Isomorphism.First.Quartic.Ordinary.RowRecover.Columns
public import GIMachine.Quartic.Affine.TopOnly.Clip
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Finite samples and truncated cosets

The rectangle test uses the representative followed by each generator
multiplied by it. The absent entry has no samples. Taking a prefix
keeps the representative and the original success bit.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked

variable {α : Type} {Γ : Context α} {d m : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    {R : ∀ a, Numbered (d a) (m a) (G a)}

theorem clip (z : ∀ a, Answer (G a)) (hm : Num Γ m)
    (hz : Word Γ (fun a => QuarticJoined.reply (R a) (z a))) :
    Word Γ (fun a => QuarticJoined.reply (R a) (Input.clip (m a) (z a))) := by
  let u := fun a => (R a).action
  obtain ⟨hl,hg⟩ := Solvable.parts u z hm hz
  refine Solvable.assemble u _ ?_ ?_ ?_
  · apply (Solvable.absent u z hz).congr
    intro a
    cases z a <;> simp [Input.clip]
  · apply Word.congr (Affine.TopOnly.takeList hm hl (hm.mul hm))
    intro a
    dsimp only
    cases z a <;> simp [Input.clip,Solvable.generators,pow_two,List.map_take]
  apply Word.congr hg
  intro a
  dsimp only
  cases z a <;> rfl

theorem sampleList (z : ∀ a, Answer (G a)) (hm : Num Γ m)
    (hz : Word Γ (fun a => QuarticJoined.reply (R a) (z a))) :
    PermList Γ (fun a => (samples (z a)).map (R a).action) := by
  let u := fun a => (R a).action
  obtain ⟨hl,hg⟩ := Solvable.parts u z hm hz
  have hw := hl.map (f := fun a p => p * u a (Solvable.representative (z a)))
    ((hl.entries hm).mul (Word.liftFin hg _) (hm.liftFin _))
  apply Word.congr (Word.iteTop hz (hw.cons hg) (PermList.empty m))
  intro a
  dsimp only [u]
  cases z a with
  | none => rfl
  | some y =>
    change (Codec.permutation _).list.put
      ((R a).action y.rep :: (y.generators.map (R a).action).map (· * (R a).action y.rep)) = _
    simp only [samples,List.map_cons,List.map_map,Function.comp_def,map_mul]

theorem belongsBit (z : ∀ a, Answer (G a)) (hm : Num Γ m)
    (hz : Word Γ (fun a => QuarticJoined.reply (R a) (z a)))
    (g : ∀ a, G a) (hg : Scan.Table Γ (fun a => (R a).action (g a))) :
    Num Γ (fun a => bit (belongs (R a) (z a) (g a) = true)) := by
  let u := fun a => (R a).action
  obtain ⟨hl,hr⟩ := Solvable.parts u z hm hz
  have h := hl.member (hg.mul (hr.inv hm) hm) hm
  apply (bit_and (bit_not (Solvable.absent u z hz)) h).congr
  intro a
  dsimp only [u]
  cases z a with
  | none => simp [belongs]
  | some y =>
    simp only [Option.some_ne_none,not_false_eq_true,true_and,Solvable.generators,
      Solvable.representative,Option.map_some,Option.getD_some,belongs,
      listGroup_map,← map_inv,← map_mul,Subgroup.mem_map_iff_mem (R a).injective]
    exact congrArg bit (propext (GI.Faithful.Linked.member_spec (R a) _ _).symm)

omit [∀ a, Group (G a)] in
theorem every {l : ∀ a, List (G a)} {P : ∀ a, G a → Prop}
    (hl : Num Γ (fun a => (l a).length))
    (hp : Num (Γ.bindFin fun a => (l a).length)
      (fun x => bit (P x.1 ((l x.1).get x.2)))) :
    Num Γ (fun a => bit (∀ g ∈ l a, P a g)) := by
  apply (First.Quartic.LabelScheme.bit_forall (q := fun a i => P a ((l a).get i))
    hl hp).congr
  intro a
  apply congrArg bit
  apply propext
  constructor
  · intro h g hg
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hg
    exact h i
  exact fun h i => h _ (List.get_mem _ _)

end GI.RAM.Quartic.Focus

