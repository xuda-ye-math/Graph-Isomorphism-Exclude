module

public import GITheory.Group.Services.Search.Atom

@[expose] public section

/-!
# Computing a maximal proper subgroup of small index

Start with a point stabilizer and scan one right transversal. Adjoin a
representative whenever the enlarged subgroup is proper. Any proper
supergroup at the end would have allowed the same additions during the
scan. A single pass therefore suffices.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def enlarge (t : List G) : List G → List G
  | [] => t
  | g :: l =>
    match D.outside s (g :: t) with
    | none => enlarge t l
    | some _ => enlarge (g :: t) l

theorem length (t l : List G) : (enlarge D s t l).length ≤ t.length + l.length := by
  induction l generalizing t with
  | nil => simp [enlarge]
  | cons g l ih =>
    rw [enlarge,List.length_cons]
    split
    · exact (ih t).trans (by omega)
    · exact (ih (g :: t)).trans (by rw [List.length_cons]; omega)

include hs in
theorem enlarged (t l : List G) (ht : listGroup t ≠ ⊤) :
    let V := listGroup (enlarge D s t l)
    listGroup t ≤ V ∧ V ≠ ⊤ ∧
      ∀ K : Subgroup G, V ≤ K → K ≠ ⊤ → ∀ g ∈ l, g ∈ K → g ∈ V := by
  induction l generalizing t with
  | nil => exact ⟨le_rfl,ht,by simp⟩
  | cons g l ih =>
    rw [enlarge]
    split
    · rename_i h
      obtain ⟨h₁,h₂,h₃⟩ := ih t ht
      refine ⟨h₁,h₂,?_⟩
      intro K hK hn a ha hm
      rcases List.mem_cons.mp ha with rfl | ha
      · have hle : listGroup (a :: t) ≤ K := by
          apply (Subgroup.closure_le _).mpr
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hm
          exact hK (h₁ (Subgroup.subset_closure hu))
        exact False.elim (hn (top_unique (hs ▸ (D.outside_none _ _ h).trans hle)))
      exact h₃ K hK hn a ha hm
    · rename_i y h
      have hp : listGroup (g :: t) ≠ ⊤ :=
        fun he => (D.outside_some _ _ h).2 (he.symm ▸ Subgroup.mem_top y)
      obtain ⟨h₁,h₂,h₃⟩ := ih (g :: t) hp
      refine ⟨le_trans (Subgroup.closure_mono (fun _ ha => List.mem_cons_of_mem g ha)) h₁,h₂,?_⟩
      intro K hK hn a ha hm
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h₁ (Subgroup.subset_closure List.mem_cons_self)
      exact h₃ K hK hn a ha hm

def above (x : X) := D.reduce (enlarge D s (D.fix x s) (Sift.orbitReps D.ρ x s))

variable (x : X)

include hs in
theorem maximal_above (hx : D.ρ.stabilizer x ≠ ⊤) :
    IsCoatom (listGroup (above D s x)) ∧
      (listGroup (above D s x)).index ≤ Fintype.card X := by
  have : Finite G := Finite.of_injective _ D.faithful
  have hf : listGroup (D.fix x s) = D.ρ.stabilizer x := by rw [D.fix_eq,hs,top_inf_eq]
  rw [above,D.reduce_eq]
  obtain ⟨hle,hp,hd⟩ := enlarged D s hs (D.fix x s) (Sift.orbitReps D.ρ x s) (hf ▸ hx)
  rw [hf] at hle
  refine ⟨⟨hp,?_⟩,(Subgroup.index_antitone hle).trans
    ((stab_bound D.ρ x).trans (Nat.card_eq_fintype_card).le)⟩
  intro K hK
  by_contra hn
  apply hK.not_ge
  intro g hg
  obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete D.ρ x s (show g ∈ listGroup s from
    hs.symm ▸ Subgroup.mem_top g)
  have hb : g * r⁻¹ ∈ D.ρ.stabilizer x := by
    rw [D.ρ.mem_stabilizer,D.ρ.act_mul,← he,D.ρ.act_inv]
  have hm : r ∈ K := by simpa [mul_assoc] using K.mul_mem (K.inv_mem (hK.le (hle hb))) hg
  have hu := hd K hK.le hn r hr hm
  simpa using (listGroup _).mul_mem (hle hb) hu

variable [Nontrivial G]

def moved : {x : X // D.ρ.stabilizer x ≠ ⊤} := by
  let g := nonidentity s (hs ▸ top_ne_bot)
  have he : ∃ x ∈ D.points, D.ρ.act x g.val ≠ x := by
    by_contra! h
    exact g.property (D.ρ.eq_of_act_eq D.faithful fun x =>
      (h x (D.covers x)).trans (D.ρ.act_one x).symm)
  let u := pick D.points (fun x => D.ρ.act x g.val ≠ x) he
  exact ⟨u.val,fun ht => u.property.2 (show g.val ∈ D.ρ.stabilizer u.val from
    ht.symm ▸ Subgroup.mem_top _)⟩

def maximal := above D s (moved D s hs).val

theorem maximal_spec : IsCoatom (listGroup (maximal D s hs)) ∧
    (listGroup (maximal D s hs)).index ≤ Fintype.card X :=
  maximal_above D s hs _ (moved D s hs).property

theorem short : (maximal D s hs).length ≤ Fintype.card X ^ 2 := D.reduce_bound _

end GI.Tables.Fixed.Recognition
