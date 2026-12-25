module

public import GIMachine.Quartic.Affine.Height.Kernel
public import GIMachine.Quartic.Affine.Height.Controls.Rows

@[expose] public section

/-!
# Projected rows before and after ambient conjugation

The source generator table is faithful. Evaluating a projection on
a conjugated source row therefore needs no extension of that projection
to the ambient group.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Controls

open Formula Image GI.Height.Compute

variable {α : Type} {Γ : Context α} (v : α → Atom.View)

section Orbit

variable (s : ∀ a, List (v a).G) (hs : ∀ a, listGroup (s a) = ⊤)
    (y : ∀ a, MapAt (v a)) (hn : Num Γ (fun a => (v a).n))
    (hsrc : Shown Γ v s) (hy : Known Γ v s y)

include hs hn hsrc hy

theorem project (u : ∀ a, (v a).G) (hu : Scan.Table Γ (fun a => (v a).act (u a))) :
    Scan.Table Γ (fun a => action (y a) (u a)) := by
  have h := hy.transfer hs hn hsrc (fun a => [u a]) ((PermList.empty _).cons hu)
  exact Atom.Probe.get (l := fun a => [u a]) (f := fun a => action (y a)) h hy.degree
    (i := fun _ => ⟨0, Nat.zero_lt_succ _⟩) (Num.const _ 0)

theorem orbit (x : ∀ a, (y a).X)
    (hx : Num Γ (fun a => ((target (y a)).e (x a)).val)) :
    Shown Γ v (fun a => Sift.orbitReps ((y a).domain.ρ.comap (y a).p) (x a) (s a)) := by
  let k := fun a u => ((target (y a)).e ((y a).domain.ρ.act (x a) ((y a).p u))).val
  refine Atom.Probe.orbitOf v s (X := fun a => (y a).X)
    (fun a => (y a).domain.ρ.comap (y a).p) x k ?_ hn hy.degree hsrc ?_
  · intro a u r
    simp only [k,Fin.val_inj]
    exact (target (y a)).e.injective.eq_iff
  intro β Δ e port hp u hu
  have h := project (Γ := Δ) (fun b => v (e b)) (fun b => s (e b)) (fun b => hs (e b))
    (fun b => y (e b)) (hn.pull e port hp) (Word.pull hsrc e port hp)
    (hy.pull e port hp) u hu
  exact Atom.Probe.move (fun b => target (y (e b))) (fun b => x (e b))
    (fun b => (y (e b)).p (u b)) (hy.degree.pull e port hp) (hx.pull e port hp) h

end Orbit

variable (F : ∀ a, Subgroup (v a).G) [∀ a, (F a).Normal]
    (s : ∀ a, List (F a)) (hs : ∀ a, listGroup (s a) = ⊤)
    (y : ∀ a, MapAt ((v a).restrict (F a))) (hn : Num Γ (fun a => (v a).n))
    (hsrc : Shown Γ (fun a => (v a).restrict (F a)) s)
    (hy : Known Γ (fun a => (v a).restrict (F a)) s y)
    (g : ∀ a, (v a).G) (hg : Scan.Table Γ (fun a => (v a).act (g a)))

include hs hn hsrc hy hg

theorem twisted (l : ∀ a, List (F a)) (hl : Shown Γ (fun a => (v a).restrict (F a)) l) :
    PermList Γ (fun a => (l a).map
      ((target (y a)).act.comp (Extension.twist (y a).p (g a)))) := by
  let r := fun a => (l a).map (MulAut.conjNormal (g a))
  have hr : PermList Γ (fun a => (r a).map ((v a).act.comp (F a).subtype)) := by
    have h : PermList Γ (fun a => (l a).map ((v a).act.comp (F a).subtype)) := hl
    apply Word.congr (h.conjugates hg hn)
    intro a
    simp only [r,List.map_map,Function.comp_def,
      MonoidHom.comp_apply,Subgroup.subtype_apply,MulAut.conjNormal_apply,map_mul,map_inv]
  apply Word.congr (hy.transfer hs hn hsrc r hr)
  intro a
  let f := fun u : F a => action (y a) u
  have e : (r a).map f = (l a).map (f ∘ MulAut.conjNormal (g a)) := List.map_map
  exact congrArg (Codec.permutation (target (y a)).n).list.put e

end GI.RAM.First.Quartic.Inflation.Affine.Height.Controls
