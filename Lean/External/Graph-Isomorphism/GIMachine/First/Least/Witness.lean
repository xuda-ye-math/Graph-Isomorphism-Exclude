module

public import GIMachine.First.Least.Pairs
public import GIMachine.First.Orbit.Pair

@[expose] public section

/-!
# Witnesses for a closure pass

The transitive rule considers every intermediate point. The image
rule considers each listed generator and its inverse, in both cases
reading the inverse array to implement the given right action.
-/

namespace GI.RAM.First.Least

open GraphIso GraphIso.Cost GraphIso.Programs

variable {var : Ty → Type}

def letters (gs : var Ty.gens) : Code var Ty.gens :=
  .bind (mapList gs permInv) fun ys => .op2 .append gs ys

def path (r : var Relation) (i j z : var .nat) : Code var .bool :=
  .bind (member r i z) fun a =>
  .bind (member r z j) fun b =>
  .op2 .and a b

def image (r : var Relation) (i j : var .nat) (g : var Ty.perm) : Code var .bool :=
  .bind (.op1 .snd g) fun inv =>
  .bind (.op2 .arrayGet inv i) fun u =>
  .bind (.op2 .arrayGet inv j) fun v =>
  member r u v

variable {v w : Ty → Type} {Γ : WfCtx v w} {i₁ j₁ z₁ : v .nat} {i₂ j₂ z₂ : w .nat}
    {r₁ : v Relation} {r₂ : w Relation} {g₁ : v Ty.perm} {g₂ : w Ty.perm}
    {s₁ : v Ty.gens} {s₂ : w Ty.gens}

theorem letters_wf (hs : ⟨Ty.gens,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (letters s₁) (letters s₂) :=
  .bind (wf_mapList hs (fun _ _ _ _ h => wf_permInv h)) fun _ _ =>
    .prim _ (.cons (by simp [hs]) (.cons (List.Mem.head _) .nil))

theorem path_wf (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ) (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ)
    (hj : ⟨.nat,j₁,j₂⟩ ∈ Γ) (hz : ⟨.nat,z₁,z₂⟩ ∈ Γ) :
    Prog.Wf true Γ (path r₁ i₁ j₁ z₁) (path r₂ i₂ j₂ z₂) :=
  .bind (member_wf hr hi hz) fun _ _ =>
    .bind (member_wf (by simp [hr]) (by simp [hz]) (by simp [hj])) fun _ _ =>
    .prim _ (.cons (by simp) (.cons (List.Mem.head _) .nil))

theorem image_wf (hr : ⟨Relation,r₁,r₂⟩ ∈ Γ) (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ)
    (hj : ⟨.nat,j₁,j₂⟩ ∈ Γ) (hg : ⟨Ty.perm,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (image r₁ i₁ j₁ g₁) (image r₂ i₂ j₂ g₂) :=
  .bind (.prim _ (.cons hg .nil)) fun _ _ =>
    .bind (.prim _ (.cons (List.Mem.head _) (.cons (by simp [hi]) .nil))) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (by simp [hj]) .nil))) fun _ _ =>
    member_wf (by simp [hr]) (by simp) (List.Mem.head _)

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n)) (gs : List G)
    (R : Finset (Fin n × Fin n)) (i j : Fin n)

theorem letters_run : Check (letters (gs.map (datum ρ))) ((Sift.letters gs).map (datum ρ))
    (7*gs.length+3) := by
  have he (g : G) : PermData.inv (datum ρ g) = datum ρ g⁻¹ := by
    rw [datum,datum,Orbit.inverse_data,map_inv]
  have hr := Lift.encoded_map (a := Ty.perm) (b := Ty.perm) gs (datum ρ)
    permInv (fun g => datum ρ g⁻¹)
    (fun g _ => (Programs.RunsWithin.permInv _).of_eq (he g))
  refine RunsWithin.bind_le hr (RunsWithin.prim_le ?_ le_rfl) ?_
  · simp [Prim.eval,Sift.letters,List.map_map,Function.comp_def]
  · simp only [Prim.cost,Args.head_cons,List.length_map]; omega

theorem path_run (z : Fin n) :
    Check (path (present R) i.val j.val z.val)
      (decide ((i,z) ∈ R ∧ (z,j) ∈ R)) (2*readCost n+1) := by
  refine RunsWithin.bind_le (member_run R i z)
    (RunsWithin.bind (member_run R z j) (RunsWithin.prim_le ?_ le_rfl)) ?_
  · simp [Prim.eval]
  · simp only [Prim.cost]; omega

theorem image_run (g : G) :
    Check (image (present R) i.val j.val (datum ρ g))
      (decide ((ρ.act i g,ρ.act j g) ∈ R)) (readCost n+3) := by
  have he (z : Fin n) : get (datum ρ g).2 z = (ρ.act z g).val :=
    (get_ofFn (fun y => ((ρ.toPerm g)⁻¹ y).val) z).trans (congrArg Fin.val (ρ.inv_toPerm_apply g z))
  apply RunsWithin.mono
  case h =>
    unfold image
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim_le (he i) le_rfl)
    run_step (RunsWithin.prim_le (he j) le_rfl)
    exact member_run R _ _
  case hc => simp only [Prim.cost]; omega

theorem paths_run :
    Check (anyList (a' := .nat) (List.range n) (path (present R) i.val j.val))
      (decide (∃ z ∈ List.finRange n, (i,z) ∈ R ∧ (z,j) ∈ R)) (n*(2*readCost n+3)+1) := by
  have h := any_run (a := .nat) (List.finRange n) Fin.val (path (present R) i.val j.val)
    (fun z => decide ((i,z) ∈ R ∧ (z,j) ∈ R)) (fun z _ => path_run R i j z)
  rw [points,List.length_finRange] at h
  refine h.of_eq ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

theorem images_run :
    Check (anyList ((Sift.letters gs).map (datum ρ)) (image (present R) i.val j.val))
      (decide (∃ g ∈ Sift.letters gs, (ρ.act i g,ρ.act j g) ∈ R))
      ((2*gs.length)*(readCost n+5)+1) := by
  have h := any_run (a := Ty.perm) (Sift.letters gs) (datum ρ) (image (present R) i.val j.val)
    (fun g => decide ((ρ.act i g,ρ.act j g) ∈ R)) (fun g _ => image_run ρ R i j g)
  rw [Sift.letters_length] at h
  refine h.of_eq ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

end GI.RAM.First.Least
