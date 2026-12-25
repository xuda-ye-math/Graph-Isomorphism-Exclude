module

public import GIReduce.Auxiliary.SingleExponential.Forest.Output
public import GIReduce.Auxiliary.SingleExponential.Forest.Refine

@[expose] public section

/-!
# Canonical transports and local coordinates

The first Schreier transversal already enumerates every orbit mask
exactly once. Use the paired entry of its transport list to label
children throughout the orbit.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion Equiv

theorem valid {q : Instance} (x : Frame history q) : group x ≤ (tree x).aut := x.valid

namespace Local

variable {q : Instance} (x : Frame history q) (u : Finset q.X)

abbrev Orbit := Tree.orbit (group x) u

def index (v : Orbit x u) : Fin (TreeOrder.orbit x u).length :=
  ⟨(TreeOrder.orbit x u).idxOf v.val,List.idxOf_lt_length_of_mem (List.mem_toFinset.mp
    (by rw [TreeOrder.orbit_set]; exact v.property))⟩

theorem get_index (v : Orbit x u) : (TreeOrder.orbit x u).get (index x u v) = v.val :=
  List.idxOf_get (index x u v).isLt

theorem index_get (j : Fin (TreeOrder.orbit x u).length) :
    index x u ⟨(TreeOrder.orbit x u).get j,by
      rw [Orbit,← TreeOrder.orbit_set]
      exact List.mem_toFinset.mpr (List.get_mem _ _)⟩ = j :=
  Fin.ext (List.get_idxOf (TreeOrder.orbit_nodup x u) j)

theorem length : (TreeOrder.orbit x u).length = (TreeOrder.transports x u).length := by
  rw [TreeOrder.synchronized,List.length_map]

def route (v : Orbit x u) : x.K :=
  ⟨(TreeOrder.transports x u).get ((index x u v).cast (length x u)),
    TreeOrder.mem_transport x u (List.get_mem _ _)⟩

theorem reached (v : Orbit x u) : regions q.X (q.π (route x u v).val) u = v.val := by
  have h := get_index x u v
  simp only [List.get_eq_getElem,TreeOrder.synchronized,List.getElem_map] at h
  exact h

def routes : Tree.Routes (group x) u where
  pick v := actionEquiv x (route x u v)
  picked := reached x u

def target (g : x.K) (v : Orbit x u) : Orbit x u :=
  Tree.shift (group x) u (actionEquiv x g) v

def residual (g : x.K) (v : Orbit x u) :=
  (route x u (target x u g v))⁻¹ * g * route x u v

theorem image (g : x.K) (v : Orbit x u) :
    q.π (residual x u g v).val = ((routes x u).turn (actionEquiv x g) v).val := by
  rw [residual,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_mul,map_inv]
  rfl

def transition (g : x.K) (v : Orbit x u) : TreeOrder.stabilizer x u :=
  ⟨(residual x u g v).val,(TreeOrder.mem_stabilizer x u _).mpr
    ⟨(residual x u g v).property,by
      rw [image]
      exact move_eq.mpr ((routes x u).turn_fixed _ _)⟩⟩

abbrev code (g : x.K) (v : Orbit x u) := TreeOrder.numbered x u (transition x u g v)

theorem observed (g : x.K) (v : Orbit x u) :
    TreeOrder.observe x u (transition x u g v) =
      ((routes x u).spin (valid x) (actionEquiv x g) v).val := by
  ext w : 1
  apply Subtype.ext
  change regions q.X (q.π (residual x u g v).val) w.val =
    regions q.X ((routes x u).turn (actionEquiv x g) v).val w.val
  rw [image]

theorem identity (g : x.K) (v : Orbit x u) :
    code x u g v = 1 ↔ (routes x u).spin (valid x) (actionEquiv x g) v = 1 := by
  rw [code,TreeOrder.numbered,MonoidHom.comp_apply,observed]
  exact (map_eq_one_iff _ (TreeOrder.labels _ _ _).permCongrHom.injective).trans
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem sign (g : x.K) (v : Orbit x u) :
    Perm.sign (code x u g v) = Perm.sign ((routes x u).spin (valid x) (actionEquiv x g) v).val := by
  rw [code,TreeOrder.numbered,MonoidHom.comp_apply,observed]
  exact Perm.sign_permCongr _ _

end Local
end GI.Auxiliary.SingleExponential.Forest
