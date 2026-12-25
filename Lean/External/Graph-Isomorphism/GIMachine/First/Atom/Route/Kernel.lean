module

public import GIMachine.First.Atom.Route.Coarse
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# Recovering the normal piece through a block kernel

The trivial-kernel branch lifts the exact child list between two
faithful actions. The other branch computes a pointwise kernel on the
first class, solves the indicated subproblem and elevates its answer.
-/

noncomputable section

namespace GI.RAM.First.Atom.Route.Coarse

open Formula GI.Service Image

variable {α : Type} {Γ : Context α} (v : α → View) [∀ a, Nontrivial (v a).G]
    [∀ a, Nontrivial (v a).X] (s : ∀ a, List (v a).G)
    (hs : ∀ a, listGroup (s a) = ⊤) (P : ∀ a, Partition (v a).D)
    (hp : ∀ a, (P a).r ≠ ⊤)
    (hc : ∀ a, Fintype.card (Quotient (P a).r) < Fintype.card (v a).X)
    (hn : Num Γ (fun a => (v a).n))
    (hg : PermList Γ (fun a => (s a).map (v a).act))
    (hm : Num Γ (fun a => Fintype.card (Quotient (P a).r)))
    (hl : Word Γ (fun a => fields ((v a).D.points.map fun y =>
      (P a).points.idxOf (Quotient.mk (P a).r y))))

include hn hg hm hl in
theorem on_quotient (ht : ∀ a, Service.trivial ((P a).kernel (s a))) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (P a) (hp a) (hc a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (P a) (hp a) (hc a)).gens.map
        (v a).act)) := by
  let j := fun a => quotient (v a) (s a) (hs a) (P a) (ht a)
  have hq := Rename.quotient v s P
    (fun a => faithful (v a) (s a) (hs a) (P a) (ht a)) hn hg hm hl
  have h := Relay.invoke j (fun a => (v a).act) hm hn hq hg
  apply h.adjust
  · intro a
    rw [route,dite_eq_left (ht a)]
    rfl
  intro a
  rw [quotient_gens _ _ _ _ _ _ (ht a)]
  rfl

include hn hg hl in
theorem on_kernel (ht : ∀ a, ¬Service.trivial ((P a).kernel (s a)))
    (hts : PermList Γ (fun a => ((P a).kernel (s a)).map (v a).act)) :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (P a) (hp a) (hc a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (P a) (hp a) (hc a)).gens.map
        (v a).act)) := by
  let w := fun a => restricted (v a) (P a)
  let g := fun a => generators (v a) (s a) (hs a) (P a)
  let e := fun a => generated (v a) (s a) (hs a) (P a)
  let p := fun a => predicate (v a) (P a)
  let dec : ∀ a, DecidablePred (p a) := fun a => (P a).dec (v a).D.first
  let nt : ∀ a, Nontrivial (w a).G := fun a =>
    nontrivial (v a) (s a) (hs a) (P a) (ht a)
  let h := fun a => (P a).stable (v a).D.first
  let hx : ∀ a, ∃ x, p a x := fun a => ⟨(v a).D.first,(P a).r.refl _⟩
  let hy := fun a => (P a).exists_other (hp a) (v a).D.first
  have hw : PermList Γ (fun a => (g a).map (w a).act) := by
    apply Word.congr hts
    exact fun a => congrArg (Codec.permutation (v a).n).list.put
      (visible_full (v a) (K (v a) (P a)) _ ((P a).kernel_eq (s a) (hs a))).symm
  have mask := Grow.block v P (fun a => (v a).D.first) hn (Grow.first v) hl
  have hk := @Pointwise.fixedPart α Γ w g p dec hn hw mask
  have hq := @Stable.step α Γ w nt g e p dec h hx hy hn hw mask hk
  let A := fun a => @Stable.result (w a) (g a) (e a) (p a) (dec a)
    (h a) (hx a) (hy a) (nt a)
  let frame := fun a => @Stable.route (w a) (g a) (e a) (p a) (dec a)
    (h a) (hx a) (hy a) (nt a)
  have he : Relay Γ (fun a => (frame a).target) (fun a =>
      packed (((v a).D.elevate (s a) (hs a) (A a)).gens.map (v a).act)) :=
    hq.map (fun ha => Grow.elevate v s hs (fun a => K (v a) (P a)) A hn hg ha)
  apply he.adjust
  · intro a
    rw [route,dite_eq_right (ht a)]
    rfl
  intro a
  rw [kernel_gens _ _ _ _ _ _ (ht a)]

include hn hg hm hl in
theorem step :
    Relay Γ (fun a => (route (v a) (s a) (hs a) (P a) (hp a) (hc a)).target)
      (fun a => packed ((result (v a) (s a) (hs a) (P a) (hp a) (hc a)).gens.map
        (v a).act)) := by
  let q := fun a => Service.trivial ((P a).kernel (s a)) = true
  have ht := Pointwise.kernel v s P hn hg hm hl
  have test : Num Γ (fun a => Image.bit (q a)) :=
    Grow.trivial v (fun a => (P a).kernel (s a)) hn ht
  apply Relay.branch test
  · let i := @Subtype.val α q
    exact @on_quotient _ _ (v ∘ i)
      (fun a => inferInstanceAs (Nontrivial (v (i a)).G))
      (fun a => inferInstanceAs (Nontrivial (v (i a)).X))
      (fun a => s (i a)) (fun a => hs (i a)) (fun a => P (i a))
      (fun a => hp (i a)) (fun a => hc (i a)) (hn.reindex i) (hg.reindex i)
      (hm.reindex i) (hl.reindex i) Subtype.property
  let i := @Subtype.val α (fun a => ¬q a)
  exact @on_kernel _ _ (v ∘ i)
    (fun a => inferInstanceAs (Nontrivial (v (i a)).G))
    (fun a => inferInstanceAs (Nontrivial (v (i a)).X))
    (fun a => s (i a)) (fun a => hs (i a)) (fun a => P (i a))
    (fun a => hp (i a)) (fun a => hc (i a)) (hn.reindex i) (hg.reindex i)
    (hl.reindex i) Subtype.property (ht.reindex i)

end GI.RAM.First.Atom.Route.Coarse
