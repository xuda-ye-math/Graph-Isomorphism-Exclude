module

public import GIMachine.First.Wreath.Ambient

@[expose] public section

/-!
# The copy of the block stabilizer and its transporter
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful Formula

def diagonalRow (v : View) (i : ℕ) :=
  emit v.degree v.arity (v.second i) (fun _ => v.first i)

def translateRow (v : View) := emit v.degree v.arity id (fun _ => v.move)

def right (v : View) :=
  (Codec.nat.put v.count ++ (List.range v.count).flatMap (diagonalRow v)) ++ translateRow v

variable {G : Type} [Group G] {d s n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

theorem right_eq (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m) (u : G)
    (v : Data s (p.children a).points.length) (hu : v.shift = R.action u)
    (hv : v.stabilizers = (Layer.stabilizerList R σ a).map
      (fun g => (R.action g.val,(p.children a).action.toPerm g))) :
    right v.view = (Payload.cosetCodec _).put ((p.right R a u).project
      (number R (p.children a).points.length)) := by
  have count : v.view.count = (Layer.stabilizerList R σ a).length := by
    rw [v.count,hv,List.length_map]
  rw [coset_put,right,count,Layer.right]
  dsimp only
  rw [List.length_map,List.flatMap_map]
  apply congrArg₂ List.append
  · apply congrArg (List.append _)
    apply Meet.produce_list
    intro i
    let k : Fin v.stabilizers.length := ⟨i.val,by rw [hv,List.length_map]; exact i.isLt⟩
    apply emit_eq
    · intro j
      have e := v.second k j
      simpa only [k,hv,List.get_eq_getElem,List.getElem_map] using! e
    · intro j x
      have e := v.first k x
      simpa only [k,hv,List.get_eq_getElem,List.getElem_map] using! e
  · apply emit_eq _ _ _ _ (fun _ => rfl)
    intro i j
    have e := v.move j
    rw [hu] at e
    exact e

variable {α : Type} {Γ : Context α} {v : α → View} {i : α → ℕ}

theorem diagonalRow_word (h : Readable Γ v) (hi : Num Γ i) :
    Word Γ (fun x => diagonalRow (v x) (i x)) :=
  emit_word (o := fun x => (v x).second (i x)) (b := fun x _ => (v x).first (i x))
    h.degree h.arity (h.lift.second hi.lift (Num.index Γ))
    (h.lift.lift.first hi.lift.lift (Num.index Γ.bind))

theorem translateRow_word (h : Readable Γ v) : Word Γ (fun x => translateRow (v x)) :=
  emit_word (o := fun _ => id) (b := fun x _ => (v x).move)
    h.degree h.arity (Num.index Γ) (h.lift.lift.move (Num.index Γ.bind))

theorem right_word (h : Readable Γ v) : Word Γ (fun x => right (v x)) :=
  (h.count.put.append (Word.tabulate' h.count (diagonalRow_word h.lift (Num.index Γ)))).append
    (translateRow_word h)

end GI.RAM.First.Blocks
