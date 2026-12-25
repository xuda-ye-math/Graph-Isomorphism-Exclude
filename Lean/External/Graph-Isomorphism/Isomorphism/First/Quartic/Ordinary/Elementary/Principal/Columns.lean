module

public import GIMachine.Quartic.Affine.TopOnly.Columns
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Evaluating a second permutation column on an arbitrary element

The first column is faithful. The second column need not be faithful,
so the generic lifting theorem for two faithful actions does not apply
in the reversed direction. Faithfulness on the graph follows from the
first column alone, and makes the recovered representative unique.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.TopOnly.Columns

open Formula Image GI.Faithful

section

variable {G : Type} [Group G] {m n : ℕ}
    (u : G →* Perm m) (v : G →* Perm n) (s : List G)

theorem reverse_pick (hu : Function.Injective u) (g : G) (hg : g ∈ listGroup s) :
    Lifts.preimage v (MonoidHom.id (Perm m)) u s (u g) = g := by
  let ρ := RightAction.ofPerm v
  let σ := RightAction.ofPerm (MonoidHom.id (Perm m))
  let xs := (List.finRange n).map (Sum.inl (β := Fin m))
  let ys := (List.finRange m).map (Sum.inr (α := Fin n))
  let l := Lifts.graphList u s
  let p := Sift.recover (GI.Paired.action ρ σ) ys xs l (1,u g)
  have hm : listGroup l = (listGroup s).map ((MonoidHom.id _).prod u) :=
    listGroup_map _ _
  have hi : Function.Injective σ.toPerm := by
    rw [show σ = _ from rfl,RightAction.toPerm_ofPerm]
    exact Function.injective_id
  have hb : Sift.IsBase (GI.Paired.action ρ σ) (ys ++ xs) (listGroup l) := by
    rw [hm]
    rintro _ ⟨t,_,rfl⟩ ht
    have e : u t = 1 := σ.eq_of_act_eq hi fun i =>
      (Sum.inr.inj (ht _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_finRange i))))).trans (σ.act_one i).symm
    have ht' : t = 1 := hu (e.trans (map_one u).symm)
    rw [ht',map_one]
  have h : (g,u g) ∈ listGroup l := hm.symm ▸
    (show (g,u g) ∈ (listGroup s).map ((MonoidHom.id _).prod u) from ⟨g,hg,rfl⟩)
  have ha : ∀ i ∈ ys, (GI.Paired.action ρ σ).act i p =
      (GI.Paired.action ρ σ).act i (1,u g) := by
    apply Sift.recover_agrees _ _ _ hb h
    rw [List.forall_mem_map]
    exact fun _ _ => rfl
  have hp : p.2 = u g := σ.eq_of_act_eq hi fun i =>
    Sum.inr.inj (ha _ (List.mem_map_of_mem (List.mem_finRange i)))
  have hm' : p ∈ listGroup l := Sift.recover_mem _ _ _ hb _
  rw [hm] at hm'
  obtain ⟨x,_,he⟩ := hm'
  change p.1 = g
  rw [← he] at hp ⊢
  exact hu hp

end

variable {α : Type} {Γ : Context α} {m n : α → ℕ}
    {G : α → Type} [∀ i, Group (G i)]
    (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, G i →* Perm (n i)) (s : ∀ i, List (G i))
    (hu : ∀ i, Function.Injective (u i))
    (hm : Num Γ m) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (s i).map (u i)))
    (ht : PermList Γ (fun i => (s i).map (v i)))

include hu hm hn hs ht

theorem forward (g : ∀ i, G i) (hg : ∀ i, g i ∈ listGroup (s i))
    (h : Scan.Table Γ (fun i => u i (g i))) : Scan.Table Γ (fun i => v i (g i)) := by
  have hp := pick v (fun i => MonoidHom.id (Perm (m i))) u s hn hm ht hs
    (fun i => u i (g i)) h
  apply Word.congr hp
  intro i
  exact congrArg (fun y => (Codec.permutation _).put (v i y))
    (reverse_pick (u i) (v i) (s i) (hu i) (g i) (hg i))

theorem forwardList {X : α → Type} (l : ∀ i, List (X i)) (f : ∀ i, X i → G i)
    (hg : ∀ i x, f i x ∈ listGroup (s i))
    (h : PermList Γ (fun i => (l i).map (fun x => u i (f i x)))) :
    PermList Γ (fun i => (l i).map (fun x => v i (f i x))) := by
  let k := fun i => (l i).length
  let e := fun i x => u i (f i x)
  have hl := Atom.Probe.count (l := l) (f := e) h
  have he := Atom.Probe.entries (l := l) (f := e) h hm
  exact Atom.Probe.mapTables (l := l) (fun i x => v i (f i x)) hl
    (forward (Γ := Γ.bindFin k) (G := fun z => G z.1) (m := fun z => m z.1)
      (n := fun z => n z.1) (fun z => u z.1) (fun z => v z.1) (fun z => s z.1) (fun z => hu z.1)
      (hm.liftFin k) (hn.liftFin k) (hs.liftFin k) (ht.liftFin k)
      (fun z => f z.1 ((l z.1).get z.2)) (fun z => hg z.1 ((l z.1).get z.2)) he)

end GI.RAM.First.Quartic.Inflation.Affine.TopOnly.Columns
