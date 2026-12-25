module

public import GIMachine.First.Quartic.Restriction.Fiber

@[expose] public section

/-!
# Group jobs and traversal of the target classes
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

variable {N : ∀ a, Subgroup (H a)} {n : ∀ a, Name (N a)}

variable [∀ a, DecidablePred (· ∈ N a)]

theorem targets_jobs (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    (h : Word Γ (fun a => rect (R a) (L a) (B a) (c a)))
    {x : ∀ a, I a} (hx : Scan.Table Γ (fun a => (R a).action ((L a).label (x a)))) :
    Word Γ (fun a => ((B a).groups (N a)).rows.flatMap fun y =>
      Driver.frame (rect (R a) ((L a).fiber (N a) (x a)) ((B a).fiber (N a) y) (c a))) := by
  let l := fun a => ((B a).groups (N a)).rows
  let k := fun a => (l a).length
  have hb := groups_word (n := n) hp hn (read_rect h).2.1
  have hr := fiber_rect (Γ := Γ.bindFin k) (H := fun z => H z.1)
    (I := fun z => I z.1) (L := fun z => L z.1)
    (J := fun z => J z.1) (B := fun z => B z.1) (c := fun z => c z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1)
    (N := fun z => N z.1) (n := fun z => n z.1)
    (x := fun z => x z.1) (y := fun z => (l z.1).get z.2)
    (hp.liftFin k) (hn.liftFin k) (h.liftFin k) (hx.liftFin k) (side_entries hb hp)
  exact Restrict.flatMap_word (l := l) (f := fun a y =>
    Driver.frame (rect (R a) ((L a).fiber (N a) (x a)) ((B a).fiber (N a) y) (c a)))
    (side_count hb) (frame_word hr)

omit [∀ a, DecidablePred (· ∈ N a)] in
theorem read_group (h : Word Γ (fun a => groupInput (R a) (L a) (B a) (c a) (n a))) :
    Num Γ p ∧ Word Γ (fun a => perms (R a) (n a).gens) ∧
      Word Γ (fun a => rect (R a) (L a) (B a) (c a)) :=
  ⟨(First.Labels.readNat h).1, First.Labels.readPair (First.Labels.readNat h).2⟩

theorem group_jobs (h : Word Γ (fun a => groupInput (R a) (L a) (B a) (c a) (n a))) :
    Word Γ (fun a => groupJobs (R a) (L a) (B a) (c a) (N a)) := by
  obtain ⟨hp,hn,hr⟩ := read_group h
  let l := fun a => ((L a).groups (N a)).rows
  let k := fun a => (l a).length
  have hl := groups_word (n := n) hp hn (read_rect hr).1
  have ht := targets_jobs (Γ := Γ.bindFin k) (H := fun z => H z.1)
    (I := fun z => I z.1) (L := fun z => L z.1)
    (J := fun z => J z.1) (B := fun z => B z.1) (c := fun z => c z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1)
    (N := fun z => N z.1) (n := fun z => n z.1)
    (x := fun z => (l z.1).get z.2)
    (hp.liftFin k) (hn.liftFin k) (hr.liftFin k) (side_entries hl hp)
  apply (Restrict.flatMap_word (l := l) (f := fun a x =>
    ((B a).groups (N a)).rows.flatMap fun y =>
      Driver.frame (rect (R a) ((L a).fiber (N a) x) ((B a).fiber (N a) y) (c a)))
    (side_count hl) ht).congr
  intro a
  simp only [groupJobs,SProd.sprod,List.product,List.flatMap_assoc,List.flatMap_map]
  rfl

end GI.RAM.First.Quartic.Restriction
