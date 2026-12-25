module

public import GIReduce.Auxiliary.SingleExponential.Forest.Display
public import GIReduce.Auxiliary.SingleExponential.Projection.Nested

@[expose] public section

/-!
# Faithful permutation domains for selected factor products

A union keeps the order of the original letters, even when different
factor domains are interleaved. The true degree is the sum of the
selected degrees. The mask fixes the omitted letters pointwise.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Forest.Display

open Recursion Equiv GI.Position.Batches.Mixed

variable {q : Instance} {x : Frame history q}
    {I : Type} [Fintype I] [DecidableEq I] (d : Display x I) (r : Finset I)

def domain := r.biUnion d.D.block

omit [DecidableEq I] in
theorem domain_size : (d.domain r).card = d.parts.width r :=
  Finset.card_biUnion (fun i _ j _ h => d.D.separate i j h)

omit [Fintype I] [DecidableEq I] in
theorem domain_stable (g : x.K) : Stable (q.π g.val) (d.domain r) := by
  intro a
  simp only [domain,Finset.mem_biUnion]
  have e (i : I) : q.π g.val a ∈ d.D.block i ↔ a ∈ d.D.block i :=
    (d.D.independent i).fixed _ (actionEquiv x g).property a
  simp only [e]

omit [DecidableEq I] in
theorem equal_on (i : I) (g h : x.K) :
    d.parts.split g i = d.parts.split h i ↔
    ∀ a ∈ d.D.block i, q.π g.val a = q.π h.val a := by
  rw [← Subtype.val_inj]
  exact d.D.act_eq d.e i (actionEquiv x g) (actionEquiv x h)

theorem on_mask (g : x.K) (a : q.X) (ha : a ∈ d.domain r) :
    q.π (d.parts.mask r g).val.val a = q.π g.val a := by
  obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp ha
  apply (d.equal_on i _ _).mp _ a hx
  rw [d.parts.component,ite_eq_left hi]

omit [DecidableEq I] in
theorem off_domain (g : d.parts.block r) (a : q.X) (ha : a ∉ d.domain r) :
    q.π g.val.val a = a := by
  obtain ⟨i,hx⟩ := d.D.cover a
  have hi : i ∉ r := fun h => ha (Finset.mem_biUnion.mpr ⟨i,h,hx⟩)
  have e : d.parts.split g.val i = d.parts.split 1 i := by
    rw [g.property i hi,map_one,Pi.one_apply]
  simpa using (d.equal_on i g.val 1).mp e a hx

def action : d.parts.block r →* Perm (Fin (d.domain r).card) :=
  (number q (d.domain r)).permCongrHom.toMonoidHom.comp
    (restrictPerm (q.π.comp (x.K.subtype.comp (d.parts.block r).subtype)) (d.domain r)
      (fun g => d.domain_stable r g.val))

omit [DecidableEq I] in
theorem acts (g : d.parts.block r) (j : Fin (d.domain r).card) :
    ((number q (d.domain r)).symm (d.action r g j)).val =
      q.π g.val.val ((number q (d.domain r)).symm j).val := by
  let e := number q (d.domain r)
  let u : Perm (d.domain r) := (q.π g.val.val).subtypePerm (d.domain_stable r g.val)
  change (e.symm (e (u (e.symm j)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [DecidableEq I] in
theorem faithful : Function.Injective (d.action r) := by
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  apply q.D.inj
  apply Perm.ext
  intro a
  by_cases ha : a ∈ d.domain r
  · let e := number q (d.domain r)
    have t := (d.acts r g (e ⟨a,ha⟩)).symm.trans
      ((congrArg (fun z : Perm (Fin (d.domain r).card) => (e.symm (z (e ⟨a,ha⟩))).val) he).trans
        (d.acts r h (e ⟨a,ha⟩)))
    simpa only [e,Equiv.symm_apply_apply] using t
  rw [d.off_domain r g a ha,d.off_domain r h a ha]

def gens := x.localList.map (d.parts.mask r)

theorem gens_top : listGroup (d.gens r) = ⊤ := d.parts.masked_top r x.local_top

theorem gens_order : (d.gens r).length = x.l.length := by
  rw [gens,List.length_map,← x.local_map,List.length_map]

end GI.Auxiliary.SingleExponential.Forest.Display
