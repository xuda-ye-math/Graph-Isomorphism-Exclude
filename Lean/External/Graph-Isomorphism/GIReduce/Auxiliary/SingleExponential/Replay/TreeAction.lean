module

public import GIReduce.Auxiliary.SingleExponential.Replay.Tree
public import GIReduce.Auxiliary.SingleExponential.Forest.History
public import GITheory.Auxiliary.SingleExponential.Forest.Orbit
public import GITheory.Group.Sift.Schreier

@[expose] public section

/-!
# Representatives and generators at a retained node

Schreier search uses a right action. The inverse of each representative
therefore carries the initial region to its corresponding orbit entry in
the original permutation coordinates. The stabilizer generators remain
in these coordinates until the last map onto the numbered children.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Recursion.TreeOrder

def motion (q : Instance) := RightAction.ofPerm ((Forest.regions q.X).comp q.π)

variable {q : Instance} (x : Frame Forest.history q) (u : Finset q.X)

abbrev reps := Sift.orbitReps (motion q) u x.l

def transports := (reps x u).map (·⁻¹)

def orbit := (reps x u).map ((motion q).act u)

theorem synchronized : orbit x u =
    (transports x u).map (fun g => Forest.regions q.X (q.π g) u) := by
  simp only [orbit,transports,List.map_map,Function.comp_def,map_inv]
  rfl

theorem mem_transport {g : q.G} (h : g ∈ transports x u) : g ∈ x.K := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  rw [← x.top]
  exact (listGroup x.l).inv_mem (Sift.orbitReps_inside (motion q) u x.l r hr)

theorem orbit_nodup : (orbit x u).Nodup := Sift.stages_nodup (motion q) u x.l _

theorem orbit_set : (orbit x u).toFinset = Forest.Tree.orbit (Forest.group x) u := by
  ext v
  rw [List.mem_toFinset,Forest.Tree.mem_orbit]
  constructor
  · rw [synchronized]
    rintro hv
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    exact ⟨q.π g,⟨g,mem_transport x u hg,rfl⟩,rfl⟩
  rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
  have h : g⁻¹ ∈ listGroup x.l := x.top.symm ▸ x.K.inv_mem hg
  obtain ⟨r,hr,he⟩ := Sift.orbitReps_complete (motion q) u x.l h
  exact List.mem_map.mpr ⟨r,hr,by
    simpa only [motion,RightAction.ofPerm_act,MonoidHom.comp_apply,map_inv,inv_inv] using he⟩

def stabilizer := x.K ⊓ (motion q).stabilizer u

theorem mem_stabilizer (g : q.G) : g ∈ stabilizer x u ↔
    g ∈ x.K ∧ Forest.regions q.X (q.π g) u = u := by
  change (g ∈ x.K ∧ (Forest.regions q.X (q.π g)).symm u = u) ↔ _
  exact and_congr Iff.rfl ((Forest.regions _ (q.π g)).symm_apply_eq.trans eq_comm)

abbrev raw := Sift.stabilizerList (motion q) u x.l

theorem raw_top : listGroup (raw x u) = stabilizer x u := by
  rw [raw,Sift.stabilizerList_correct,x.top]
  rfl

def generators : List (stabilizer x u) :=
  (raw x u).attach.map fun g =>
    ⟨g.val,raw_top x u ▸ (show g.val ∈ listGroup (raw x u) from Subgroup.subset_closure g.property)⟩

theorem map_generators : (generators x u).map (stabilizer x u).subtype = raw x u := by
  rw [generators,List.map_map]
  exact (List.attach_map_val (l := raw x u) (f := id)).trans (List.map_id _)

theorem top : listGroup (generators x u) = ⊤ := by
  apply Subgroup.map_injective (stabilizer x u).subtype_injective
  rw [← listGroup_map,map_generators,raw_top,Subgroup.map_top,Subgroup.subtype_range]

theorem in_scope (g : stabilizer x u) :
    q.π g.val ∈ Forest.scope u ((Forest.tree x).children u) := by
  have h := (mem_stabilizer x u g.val).mp g.property
  have hv : Forest.group x ≤ (Forest.tree x).aut := x.valid
  exact (Forest.tree x).in_scope (hv ⟨g.val,h.1,rfl⟩) (Forest.move_eq.mp h.2)

def observe : stabilizer x u →* Equiv.Perm ((Forest.tree x).children u) :=
  Forest.induced (q.π.comp (stabilizer x u).subtype) ((Forest.tree x).children u)
    (fun g w hw => ((Forest.mem_scope.mp (in_scope x u g)).2 w).mpr hw)

theorem range : (observe x u).range = (Forest.tree x).image (Forest.group x) u := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨q.π g.val,in_scope x u g⟩,⟨g.val,g.property.1,rfl⟩,rfl⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨r,hr,he⟩ : ∃ g ∈ x.K, q.π g = p.val := hp
  have h : r ∈ stabilizer x u := (mem_stabilizer x u r).mpr
    ⟨hr,by rw [he]; exact Forest.move_eq.mpr (Forest.mem_scope.mp p.property).1⟩
  refine ⟨⟨r,h⟩,Equiv.Perm.ext fun w => Subtype.ext ?_⟩
  change Forest.regions _ (q.π r) w.val = Forest.regions _ p.val w.val
  rw [he]

def numbered :=
  (labels q (Forest.tree x) u).permCongrHom.toMonoidHom.comp (observe x u)

def images := (generators x u).map (numbered x u)

theorem images_top : listGroup (images x u) =
    ((Forest.tree x).image (Forest.group x) u).map
      (labels q (Forest.tree x) u).permCongrHom.toMonoidHom := by
  rw [images,listGroup_map,top,Subgroup.map_top,numbered,MonoidHom.range_comp,range]

end GI.Auxiliary.SingleExponential.Recursion.TreeOrder
