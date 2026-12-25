module

public import GIMachine.First.Wreath.Read
public import GIMachine.Graph.Rooted.Formula.Substitution

@[expose] public section

/-!
# Ambient generators

Each block contributes all the single-coordinate generators and then
one swap with each block. Diagonal swaps are retained as identities.
-/

namespace GI.RAM.First.Blocks

open GI.Faithful GI.Tables Formula

variable {G : Type} [Group G] {d s q : ℕ}

def row (R : Numbered d s G) (q : ℕ) (z : Wreath G (Fin q)) :=
  (Codec.permutation (q+q*s)).put (number R q z)

theorem list_put (R : Numbered d s G) (xs : List (Wreath G (Fin q))) :
    (Codec.permutation (q+q*s)).list.put (xs.map (number R q)) =
      Codec.nat.put xs.length ++ xs.flatMap (row R q) := by
  change Codec.nat.put (xs.map (number R q)).length ++
    (xs.map (number R q)).flatMap (Codec.permutation (q+q*s)).put = _
  rw [List.length_map,List.flatMap_map]
  rfl

theorem coset_put (R : Numbered d s G) (z : GeneratorCoset (Wreath G (Fin q))) :
    (Payload.cosetCodec (q+q*s)).put (z.project (number R q)) =
      (Codec.nat.put z.generators.length ++ z.generators.flatMap (row R q)) ++ row R q z.rep :=
  congrArg (fun w => w ++ row R q z.rep) (list_put R z.generators)

def localRow (s q i : ℕ) (f : ℕ → ℕ) :=
  emit s q id (fun k j => if k = i then f j else j)

theorem localRow_eq (R : Numbered d s G) (i : Fin q) (g : G)
    (f : ℕ → ℕ) (hf : ∀ j : Fin s, f j.val = (R.action g j).val) :
    localRow s q i.val f = row R q (Wreath.singleMap G _ i g) := by
  apply emit_eq _ _ _ _ (fun _ => rfl)
  intro k j
  change _ = (R.action (Pi.mulSingle (M := fun _ => G) i g k) j).val
  by_cases h : k = i
  · subst k
    rw [ite_eq_left rfl,Pi.mulSingle_eq_same,hf]
  · rw [ite_eq_right (mt Fin.ext h),Pi.mulSingle_eq_of_ne h,map_one]
    rfl

def swap (i j k : ℕ) := if k = i then j else if k = j then i else k

theorem swap_eq (i j k : Fin q) : swap i.val j.val k.val = (Equiv.swap i j k).val := by
  by_cases h : k = i
  · subst k
    simp [swap]
  by_cases g : k = j
  · subst k
    simp [swap,mt Fin.ext h]
  simp [swap,mt Fin.ext h,mt Fin.ext g,Equiv.swap_apply_of_ne_of_ne h g]

def swapRow (s q i j : ℕ) := emit s q (swap i j) (fun _ => id)

theorem swapRow_eq (R : Numbered d s G) (i j : Fin q) :
    swapRow s q i.val j.val = row R q (Wreath.blockMap G _ (Equiv.swap i j)) := by
  apply emit_eq _ _ _ _ (swap_eq i j)
  intro k x
  change x.val = (R.action 1 x).val
  rw [map_one]
  rfl

def ambient (v : View) :=
  Codec.nat.put (v.arity * (v.size + v.arity)) ++
    (List.range v.arity).flatMap (fun i =>
      (List.range v.size).flatMap (fun k => localRow v.degree v.arity i (v.generator k)) ++
      (List.range v.arity).flatMap (fun j => swapRow v.degree v.arity i j))

theorem ambient_exact (R : Numbered d s G) (v : Data s q) (hv : v.ambient = R.gens.map R.action) :
    ambient v.view =
      (Codec.permutation (q+q*s)).list.put ((Wreath.generators q R.gens).map (number R q)) := by
  have size : v.view.size = R.gens.length := by rw [v.size,hv,List.length_map]
  rw [list_put,Wreath.generators_length,ambient,size]
  apply congrArg (List.append _)
  rw [Wreath.generators,List.flatMap_assoc]
  apply emit_fin
  intro i
  rw [List.flatMap_append,List.flatMap_map,List.flatMap_map]
  apply congrArg₂ List.append
  · apply Meet.produce_list
    intro k
    apply localRow_eq
    intro j
    have e := v.generator ⟨k.val,by rw [hv,List.length_map]; exact k.isLt⟩ j
    simpa only [hv,List.get_eq_getElem,List.getElem_map] using! e
  · exact emit_fin (fun j => swapRow_eq R i j)

variable {α : Type} {Γ : Context α} {v : α → View} {i j : α → ℕ}

theorem localRow_word {s q : α → ℕ} {f : α → ℕ → ℕ}
    (hs : Num Γ s) (hq : Num Γ q) (hi : Num Γ i) (hf : Num Γ.bind (fun z => f z.1 z.2)) :
    Word Γ (fun x => localRow (s x) (q x) (i x) (f x)) :=
  emit_word (o := fun _ => id) (b := fun x k j => if k = i x then f x j else j)
    hs hq (Num.index Γ) (Num.iteEq (Num.index Γ).lift hi.lift.lift hf.under (Num.index Γ.bind))

theorem swap_num {k : α → ℕ} (hi : Num Γ i) (hj : Num Γ j) (hk : Num Γ k) :
    Num Γ (fun x => swap (i x) (j x) (k x)) :=
  Num.iteEq hk hi hj (Num.iteEq hk hj hi hk)

theorem swapRow_word (h : Readable Γ v) (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun x => swapRow (v x).degree (v x).arity (i x) (j x)) :=
  emit_word (o := fun x => swap (i x) (j x)) (b := fun _ _ => id) h.degree h.arity
    (swap_num hi.lift hj.lift (Num.index Γ)) (Num.index Γ.bind)

set_option maxHeartbeats 600000 in
theorem ambient_word (h : Readable Γ v) : Word Γ (fun x => ambient (v x)) := by
  have first := Word.tabulate' h.size.lift (localRow_word h.degree.lift.lift h.arity.lift.lift
    (Num.index Γ).lift (f := fun z => (v z.1.1).generator z.2)
    (h.lift.lift.lift.generator (Num.index Γ.bind).lift (Num.index Γ.bind.bind)))
  have second := Word.tabulate' h.arity.lift
    (swapRow_word h.lift.lift (Num.index Γ).lift (Num.index Γ.bind))
  exact (h.arity.mul (h.size.add h.arity)).put.append (Word.tabulate' h.arity (first.append second))

end GI.RAM.First.Blocks
