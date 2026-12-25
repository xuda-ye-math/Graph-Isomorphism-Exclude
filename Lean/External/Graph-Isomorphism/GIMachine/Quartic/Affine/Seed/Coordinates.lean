module

public import GIMachine.Quartic.Affine.Seed.Routes
public import GIMachine.Quartic.Affine.Seed.Wreath

@[expose] public section

/-!
# Permutation coordinates of all ambient generators

Each generator induces its permutation of the factor rows. Its local
action is evaluated on the loop obtained by moving to a row, applying
the generator, and returning along the representative of the image.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Seed

open Formula Image GI.Faithful GI.Vector.Affine

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} {w : ∀ a, (x a).Seed}
    {n : α → ℕ}

def Loops (Γ : Context α) (u : ∀ a, (M a).G →* Perm (m a)) (x : ∀ a, Job (M a))
    (w : ∀ a, (x a).Seed)
    (f : ∀ a, (w a).labels.stabilizer ((w a).label 1) →* Perm (n a)) : Prop :=
  ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
    (∀ i z, Δ.val (r i) z = Γ.val i (e z)) →
    ∀ g : ∀ z, (w (e z)).labels.stabilizer ((w (e z)).label 1),
      Scan.Table Δ (fun z => u (e z) (g z).val) →
      Scan.Table Δ (fun z => f (e z) (g z))

variable {f : ∀ a, (w a).labels.stabilizer ((w a).label 1) →* Perm (n a)}

theorem Loops.pull (l : Loops Γ u x w f) {β : Type} {Δ : Context β}
    (e : β → α) (r : Γ.Key → Δ.Key) (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Loops Δ (M := fun z => M (e z)) (fun z => u (e z)) (fun z => x (e z))
      (fun z => w (e z)) (fun z => f (e z)) := by
  intro γ Ξ a s hs g hg
  exact l Ξ (e ∘ a) (s ∘ r) (fun i z => (hs (r i) z).trans (he i (a z))) g hg

theorem Loops.liftFin (l : Loops Γ u x w f) (k : α → ℕ) :
    Loops (Γ.bindFin k) (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1)
      (fun z => w z.1) (fun z => f z.1) :=
  l.pull Sigma.fst some (fun _ _ => rfl)

namespace Input

variable [∀ a, DecidableEq (P a)]

variable (h : Input Γ u x w)
include h

theorem bundled (hn : Num Γ n) (l : Loops Γ u x w f) :
    PermList Γ (fun a => (M a).gens.map (fun g =>
      Wreath.numbered (w a).points.length (MonoidHom.id (Perm (n a)))
        ⟨fun j => f a ((w a).route ((w a).label 1) ((w a).index.symm j) g),
          (w a).rowAction.toPerm g⟩)) := by
  let s := fun a => (M a).gens
  let k := fun a => (s a).length
  let g := fun z : Σ a, Fin (k a) => (s z.1).get z.2
  let q := fun z : Σ a, Fin (k a) => (w z.1).points.length
  have t := h.liftFin k
  have hg := Atom.Probe.entries (l := s) (f := fun a => u a) h.perms h.degree
  have row := (t.liftFin q).route Sigma.snd (Num.finIndex (Γ.bindFin k) q)
    (fun z => g z.1) (hg.liftFin q)
  have loop := (l.liftFin k) ((Γ.bindFin k).bindFin q) Sigma.fst some (fun _ _ => rfl)
    (fun z => (w z.1.1).route ((w z.1.1).label 1) ((w z.1.1).index.symm z.2) (g z.1)) row
  let z : ∀ a, (M a).G → Wreath (Perm (n a)) (Fin (w a).points.length) :=
    fun a g => ⟨fun j => f a ((w a).route ((w a).label 1)
      ((w a).index.symm j) g), (w a).rowAction.toPerm g⟩
  have tables := numbered (Γ := Γ.bindFin k) (n := fun b => n b.1) (q := q)
    (fun b => z b.1 (g b)) (hn.liftFin k) t.rows (t.outer g hg) loop
  exact Atom.Probe.mapTables (l := s) (n := fun a => (w a).points.length +
    (w a).points.length * n a)
    (fun a g => Wreath.numbered (w a).points.length (MonoidHom.id (Perm (n a))) (z a g))
    (Atom.Probe.count (l := s) (f := fun a => u a) h.perms) tables

theorem coordinates (τ : ∀ a, MulAut ((w a).image ((w a).label 1)) →* Perm (n a))
    (hn : Num Γ n)
    (l : Loops Γ u x w (fun a => (τ a).comp ((w a).conjugation ((w a).label 1)))) :
    PermList Γ (fun a => (M a).gens.map
      ((Wreath.numbered (w a).points.length (MonoidHom.id _)).comp
        ((w a).coordinates ((w a).label 1) (τ a)))) := by
  have hh := h.bundled (f := fun a => (τ a).comp ((w a).conjugation ((w a).label 1))) hn l
  apply Word.congr hh
  intro a
  apply congrArg (Codec.permutation _).list.put
  apply List.map_congr_left
  intro g _
  rw [MonoidHom.comp_apply]
  apply congrArg (Wreath.numbered (w a).points.length (MonoidHom.id (Perm (n a))))
  exact Wreath.ext (funext fun _ => rfl) rfl

theorem action (C : ∀ a, (w a).Chart ((w a).label 1))
    (hn : Num Γ (fun a => (C a).n)) (l : Loops Γ u x w (fun a => (C a).map)) :
    PermList Γ (fun a => (M a).gens.map (C a).action) := by
  have hh := h.bundled (f := fun a => (C a).map) hn l
  apply Word.congr hh
  intro a
  apply congrArg (Codec.permutation _).list.put
  apply List.map_congr_left
  intro g _
  rw [Job.Seed.Chart.action,MonoidHom.comp_apply]
  apply congrArg (C a).encode
  exact Wreath.ext (funext fun _ => rfl) rfl

end Input
end GI.RAM.First.Quartic.Inflation.Affine.Seed
