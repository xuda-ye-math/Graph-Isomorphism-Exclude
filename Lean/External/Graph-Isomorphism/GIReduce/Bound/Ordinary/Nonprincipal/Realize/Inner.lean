module

public import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Class
public import GIReduce.Bound.Ordinary.Nonprincipal.Summands

@[expose] public section

/-!
# Independent inner automorphisms in the orbit image

A lifted simple factor contributes a single inner coordinate. If the
visible upper image lies in the top kernel image, replace each lift
by a kernel element with the same linear action. The section argument
identifies their local coordinates without requiring containment on
the original cover.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {x : Job N} (w : x.Seed)
    (s : List N.G) [(listGroup s).Normal] (O : w.Orbit s)

theorem upper_in_orbitStab : w.U ≤ w.OrbitStab s O := by
  intro g hg
  have he := w.orbit_move s (w.orbitRep s O) g
  rw [w.upper_fixes _ hg,w.orbitRep_spec] at he
  exact he.symm

def positionAttach (j : w.OrbitPosition s O) : w.lift j.val →* w.OrbitStab s O :=
  inclusion ((w.upper_le _).trans (w.upper_in_orbitStab s O))

theorem orbitAut_single (j : w.OrbitPosition s O) (g : w.lift j.val) :
    w.orbitAut s O (w.positionAttach s O j g) =
      Wreath.singleMap _ _ j (MulAut.conj (w.readFactor (w.orbitRep s O) j.val g)) := by
  refine Wreath.ext (funext fun k => ?_) ((w.orbitAut_outer s O _).mpr
    fun k => w.upper_fixes _ (w.upper_le _ g.property))
  change w.conjugation _ (w.route _ k.val g.val) =
    Pi.mulSingle (M := fun _ => MulAut (w.Reference s O)) j _ k
  by_cases h : k = j
  · subst k
    rw [Pi.mulSingle_eq_same,w.readFactor_conj]
  rw [Pi.mulSingle_eq_of_ne h]
  exact (w.local_ker _ k.val g.val (w.upper_fixes _ (w.upper_le _ g.property))).mpr
    (w.centralizes (fun he => h (Subtype.ext he.symm)) g.property)

def independentInner : (w.OrbitPosition s O → w.Reference s O) →*
    Wreath (MulAut (w.Reference s O)) (w.OrbitPosition s O) :=
  (Wreath.baseMap _ _).comp (MonoidHom.pi fun j =>
    MulAut.conj.comp (Pi.evalMonoidHom (fun _ => w.Reference s O) j))

theorem independentInner_injective : Function.Injective (w.independentInner s O) := by
  intro a b h
  funext j
  exact Simple.conj_injective (congrFun (congrArg Wreath.base h) j)

def kernelAut := (w.orbitAut s O).comp (w.orbit_inclusion s O)

variable (hu : w.U.map N.action.left.rangeRestrict ≤ (listGroup s).map N.action.left.rangeRestrict)

include hu

theorem kernelAut_covers (g : w.OrbitStab s O) (hg : g.val ∈ w.U) :
    w.orbitAut s O g ∈ (w.kernelAut s O).range := by
  obtain ⟨y,hy,he⟩ := hu (mem_map_of_mem _ hg)
  refine ⟨⟨y,hy⟩,?_⟩
  refine (w.orbitAut s O).eq_iff.mpr (w.linearAt_kernel s O ?_)
  exact (w.linearAt s O).eq_iff.mp he

theorem independentInner_inside (a : w.OrbitPosition s O → w.Reference s O) :
    w.independentInner s O a ∈ (w.kernelAut s O).range := by
  change a ∈ (w.kernelAut s O).range.comap (w.independentInner s O)
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro j
  obtain ⟨g,hg⟩ := w.readFactor_onto (w.orbitRep s O) j.val (a j)
  have hm := w.kernelAut_covers s O hu (w.positionAttach s O j g) (w.upper_le _ g.property)
  rw [w.orbitAut_single,hg] at hm
  rw [mem_comap]
  refine Eq.mpr (congrArg (· ∈ (w.kernelAut s O).range) ?_) hm
  refine Wreath.ext ?_ rfl
  funext k
  change MulAut.conj (Pi.mulSingle (M := fun _ => w.Reference s O) j (a j) k) =
    Pi.mulSingle (M := fun _ => MulAut (w.Reference s O)) j (MulAut.conj (a j)) k
  by_cases he : k = j
  · subst k
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne he,Pi.mulSingle_eq_of_ne he,map_one]

theorem kernelAut_lower :
    Nat.card (w.Reference s O) ^ w.positionCount s O ≤ Nat.card (w.kernelAut s O).range := by
  rw [w.positionCount_eq,← Nat.card_fun]
  exact Nat.card_le_card_of_injective
    ((w.independentInner s O).codRestrict _ (w.independentInner_inside s O hu))
    (fun _ _ h => w.independentInner_injective s O (congrArg Subtype.val h))

theorem positionCount_log :
    w.positionCount s O ≤ Nat.log 2 (Nat.card (w.kernelAut s O).range) :=
  Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left Finite.one_lt_card _).trans (w.kernelAut_lower s O hu))

end GI.Vector.Affine.Job.Seed
