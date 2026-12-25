module

public import GIMachine.First.Atom.Probe.Visit

@[expose] public section

/-!
# The centralizer search as a bounded RAM computation

Starting in the input coset, visit every point in domain order. The
saved state retains both the subgroup generators and the representative.
The projection alone suffices for dense-piece recovery.
-/

noncomputable section

namespace GI.RAM.First.Atom.Probe

open Formula Image

variable {α : Type} {Γ : Context α} (v : α → View) (s : ∀ a, List (v a).G)
    (g : ∀ a, (v a).G)

theorem centralizeSaved (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Saved Γ v (fun a => (v a).D.centralize (s a) (g a)) := by
  let l := fun a => (v a).D.points
  let f := fun a => visitStep (v a) (s a)
  let t := fun a => (v a).D.reduce (s a)
  let init := fun a => some (t a,g a)
  have start := save v t g (short v s hn hs) hg
  have run : Saved Γ v (fun a => (l a).foldl (f a) (init a)) := by
    refine fold v init l f hn start (points_length v hn)
      (fun a => visit_size (v a) (s a)) ?_
    intro β Δ e port hp i hi z hz
    let d := fun b => v (e b)
    let xs := fun b => l (e b)
    have hx := Pointwise.get_num d xs i ((Pointwise.all_points v hn).pull e port hp) hi
    exact visit_step d (fun b => s (e b)) (fun b => (xs b).get (i b)) z
      (hn.pull e port hp) (hs.pull e port hp) hx hz
  apply Word.congr run
  intro a
  dsimp only [f]
  rw [visit_eq]
  rfl

theorem centralize (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    PermList Γ (fun a =>
      (((v a).D.centralize (s a) (g a)).toList.map Prod.snd).map (v a).act) :=
  output v (fun a => (v a).D.centralize (s a) (g a)) hn (centralizeSaved v s g hn hs hg)

end GI.RAM.First.Atom.Probe
