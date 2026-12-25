module

public import GIMachine.First.Factor.Columns
public import GIMachine.First.Quartic.LabelScheme.Schreier

@[expose] public section

/-!
# Carrying a second permutation column through an orbit

The first column controls equality of orbit points, and the second
column records the images requested by the narrow chart. Pairing
them at input avoids recovering a lift of each intermediate product.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct

open Formula Image Atom GI.Faithful
open GI.RAM.First.Affine.Chart

def pair {m n : ℕ} {G : Type} [Group G] (f : G →* Perm m) (k : G →* Perm n) :
    G →* Perm (m+n) :=
  (Factor.encodeColumn m n).comp (f.prod k)

variable {α : Type} {Γ : Context α} {m n : α → ℕ}
    {G X : α → Type} [∀ a, Group (G a)]
    {ρ : ∀ a, RightAction (G a) (X a)} {v t : ∀ a, X a}
    {f : ∀ a, G a →* Perm (m a)} {k : ∀ a, G a →* Perm (n a)}

abbrev Hits (Γ : Context α) (ρ : ∀ a, RightAction (G a) (X a)) (v t : ∀ a, X a)
    (f : ∀ a, G a →* Perm (m a)) : Prop :=
  ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i z, Δ.val (r i) z = Γ.val i (e z)) →
    ∀ g : ∀ z, G (e z), Scan.Table Δ (fun z => f (e z) (g z)) →
      Num Δ (fun z => bit ((ρ (e z)).act (v (e z)) (g z) = t (e z)))

theorem join (s : ∀ a, List (G a)) (hm : Num Γ m) (hn : Num Γ n)
    (hf : PermList Γ (fun a => (s a).map (f a)))
    (hk : PermList Γ (fun a => (s a).map (k a))) :
    PermList Γ (fun a => (s a).map (pair (f a) (k a))) :=
  Pointwise.join_list s (fun a => f a) (fun a => pair (f a) (k a)) (fun a => k a)
    hm hn hf hk (fun a g => Factor.left (f a g,k a g)) (fun a g => Factor.right (f a g,k a g))

theorem fst {g : ∀ a, G a} (hm : Num Γ m)
    (h : Scan.Table Γ (fun a => pair (f a) (k a) (g a))) :
    Scan.Table Γ (fun a => f a (g a)) :=
  Pointwise.left_table (m := n) hm h (fun a => Factor.left (f a (g a),k a (g a)))

theorem snd {g : ∀ a, G a} (hm : Num Γ m) (hn : Num Γ n)
    (h : Scan.Table Γ (fun a => pair (f a) (k a) (g a))) :
    Scan.Table Γ (fun a => k a (g a)) := by
  have ix : Num (Γ.bindFin n) (fun b => (Fin.natAdd (m b.1) b.2).val) :=
    (hm.liftFin n).add (Num.finIndex Γ n)
  have hy := (h.liftFin n).apply (j := fun b => Fin.natAdd (m b.1) b.2) ix
  apply Scan.table hn
  apply (hy.sub (hm.liftFin n)).congr
  intro b
  rw [show pair (f b.1) (k b.1) (g b.1) (Fin.natAdd (m b.1) b.2) =
    Fin.natAdd (m b.1) (k b.1 (g b.1) b.2) from Factor.right _ _,Fin.val_natAdd,
    Nat.add_sub_cancel_left]

theorem second (s : ∀ a, List (G a)) (hm : Num Γ m) (hn : Num Γ n)
    (h : PermList Γ (fun a => (s a).map (pair (f a) (k a)))) :
    PermList Γ (fun a => (s a).map (k a)) := by
  let l := fun a => (s a).length
  let p := fun a => ⇑(pair (f a) (k a))
  have hl := Probe.count (Γ := Γ) (n := fun a => m a + n a) (l := s) (f := p) h
  have he := Probe.entries (Γ := Γ) (n := fun a => m a + n a) (l := s) (f := p) h (hm.add hn)
  refine Probe.mapTables (Γ := Γ) (n := n) (l := s) (fun a => k a) hl ?_
  exact snd (Γ := Γ.bindFin l) (G := fun z => G z.1)
    (m := fun z => m z.1) (n := fun z => n z.1)
    (f := fun z => f z.1) (k := fun z => k z.1)
    (g := fun z => (s z.1).get z.2) (hm.liftFin l) (hn.liftFin l) he

theorem jointMatches (k : ∀ a, G a →* Perm (n a)) (hm : Num Γ m) (h : Seed.Matches Γ ρ v f) :
    Seed.Matches Γ ρ v (fun a => pair (f a) (k a)) := by
  intro β Δ e r he g l hg hl
  have hp := hm.pull e r he
  exact h Δ e r he g l
    (fst (f := fun b => f (e b)) (k := fun b => k (e b)) (g := g) hp hg)
    (fst (f := fun b => f (e b)) (k := fun b => k (e b)) (g := l) hp hl)

theorem target (k : ∀ a, G a →* Perm (n a)) (hm : Num Γ m) (h : Hits Γ ρ v t f) :
    Hits Γ ρ v t (fun a => pair (f a) (k a)) := by
  intro β Δ e r he g hg
  exact h Δ e r he g
    (fst (f := fun b => f (e b)) (k := fun b => k (e b)) (g := g) (hm.pull e r he) hg)

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct
