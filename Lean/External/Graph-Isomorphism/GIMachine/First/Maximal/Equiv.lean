module

public import GIMachine.First.Maximal.Formula

@[expose] public section

/-!
# Preserving the ordered partition search under a point numbering

Equivariance identifies each simultaneous closure pass. Agreement
of the ordered point lists also identifies the first acceptable
pair in each round, including the case in which there is no pair.
-/

namespace GI.RAM.First.Maximal

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {G : Type} [Group G] {ρ : RightAction G X} {σ : RightAction G Y}
    {e : X ≃ Y} {xs : List X} {ys : List Y} (gs : List G)
    {R : Finset (X × X)} {S : Finset (Y × Y)}

def Same (e : X ≃ Y) (R : Finset (X × X)) (S : Finset (Y × Y)) :=
  ∀ x y, (x,y) ∈ R ↔ (e x,e y) ∈ S

namespace Same

omit [Fintype X] [Fintype Y] in
theorem insert_pair (h : Same e R S) (p : X × X) :
    Same e (insert p R) (insert (Prod.map e e p) S) := by
  intro x y
  rcases p with ⟨u,v⟩
  simp only [Finset.mem_insert,Prod.map_apply,Prod.mk.injEq,e.injective.eq_iff,h x y]

omit [DecidableEq X] [DecidableEq Y] in
theorem full (h : Same e R S) : R = Finset.univ ↔ S = Finset.univ := by
  constructor
  · intro he
    apply Finset.eq_univ_of_forall
    rintro ⟨x,y⟩
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    exact (h u v).mp (he.symm ▸ Finset.mem_univ _)
  intro he
  apply Finset.eq_univ_of_forall
  rintro ⟨x,y⟩
  exact (h x y).mpr (he.symm ▸ Finset.mem_univ _)

omit [DecidableEq X] [DecidableEq Y] in
theorem rounds (h : Same e R S) {f : Finset (X × X) → Finset (X × X)}
    {g : Finset (Y × Y) → Finset (Y × Y)}
    (hfg : ∀ {A B}, Same e A B → Same e (f A) (g B)) :
    Same e (GI.Blocks.rounds f R (Fintype.card (X × X)))
      (GI.Blocks.rounds g S (Fintype.card (Y × Y))) := by
  rw [Fintype.card_congr (e.prodCongr e)]
  induction Fintype.card (Y × Y) with
  | zero => exact h
  | succ n ih => exact hfg ih

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem product_map (l l' : List X) (e : X ≃ Y) :
    (l.product l').map (Prod.map e e) = (l.map e).product (l'.map e) := by
  simp [List.product,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

variable (order : xs.map e = ys) (act : ∀ x g, e (ρ.act x g) = σ.act (e x) g)
include order act

theorem pass (h : Same e R S) :
    Same e (GI.Blocks.pass ρ xs gs R) (GI.Blocks.pass σ ys gs S) := by
  intro x y
  rw [GI.Blocks.mem_pass,GI.Blocks.mem_pass]
  refine or_congr (h x y) (or_congr e.injective.eq_iff.symm (or_congr (h y x)
    (or_congr ?_ ?_)))
  · rw [← order]
    constructor
    · rintro ⟨z,hz,hxz,hzy⟩
      exact ⟨e z,List.mem_map_of_mem hz,(h x z).mp hxz,(h z y).mp hzy⟩
    rintro ⟨z,hz,hxz,hzy⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    exact ⟨w,hw,(h x w).mpr hxz,(h w y).mpr hzy⟩
  exact exists_congr fun g => and_congr_right fun _ => by
    rw [h,act,act]

theorem close (h : Same e R S) :
    Same e (GI.Blocks.close ρ xs gs R) (GI.Blocks.close σ ys gs S) :=
  h.rounds (fun hab => hab.pass gs order act)

theorem pick (h : Same e R S) :
    (GI.Blocks.pick ρ xs gs R).map (Prod.map e e) = GI.Blocks.pick σ ys gs S := by
  have prod : (xs.product xs).map (Prod.map e e) = ys.product ys := by
    rw [product_map,order]
  unfold GI.Blocks.pick
  rw [← prod,List.find?_map]
  apply congrArg (Option.map (Prod.map e e))
  apply congrArg (fun f => (xs.product xs).find? f)
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  exact and_congr (not_congr (h p.1 p.2))
    (not_congr ((h.insert_pair p).close gs order act).full)

theorem merge (h : Same e R S) :
    Same e (GI.Blocks.merge ρ xs gs R) (GI.Blocks.merge σ ys gs S) := by
  rw [GI.Blocks.merge,GI.Blocks.merge,← h.pick gs order act]
  cases GI.Blocks.pick ρ xs gs R with
  | none => exact h
  | some p => exact (h.insert_pair p).close gs order act

theorem search : Same e (GI.Blocks.search ρ xs gs) (GI.Blocks.search σ ys gs) := by
  have empty : Same e ∅ ∅ := by intro x y; simp
  exact (empty.close gs order act).rounds (fun hab => hab.merge gs order act)

end Same
end GI.RAM.First.Maximal
