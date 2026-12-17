import Target
import SmallPowerCaterpillar

open SimpleGraph
open Poklukar.Caterpillar
open Trureturing.OpenProblems.BinghamCaterpillarPs3Family (Vertex)
open scoped Classical

namespace SmallPowerLabels

abbrev spineCounts (m c K : ℕ) := extend (canonicalCounts m c K)

abbrev Shape (m c K : ℕ) := Vertex (parts (spineCounts m c K))

private def slotRank (m : ℕ) (i : Fin (m+2)) : ℕ :=
  if hi : 0 < i.val ∧ i.val ≤ m then
    ((alternatingOrder m).symm ⟨i.val-1,by omega⟩).val
  else 0

private theorem slotRank_internal {m : ℕ} (i : Fin m) :
    slotRank m (internal i) = ((alternatingOrder m).symm i).val := by
  have e : (internal i).val = i.val+1 := rfl
  have h : 0 < (internal i).val ∧ (internal i).val ≤ m := by
    rw [e]
    exact ⟨Nat.succ_pos _,i.isLt⟩
  unfold slotRank
  rw [dite_eq_left h]
  exact congrArg (fun t : Fin m => ((alternatingOrder m).symm t).val)
    (Fin.ext (by change (internal i).val-1 = i.val; omega))

private theorem leaf_inside {m c K : ℕ} (i : Fin (m+2)) (j : Fin (spineCounts m c K i)) :
    ∃ t : Fin m, i = internal t := by
  have h0 : i.val ≠ 0 := by
    intro e
    have hi : i = 0 := Fin.ext e
    subst i
    have hj := j.isLt
    simp at hj
  have hlast : i.val ≠ m+1 := by
    intro e
    have hi : i = Fin.last (m+1) := Fin.ext e
    subst i
    have hj := j.isLt
    simp at hj
  have bound := i.isLt
  exact ⟨⟨i.val-1,by omega⟩, Fin.ext (by
    change i.val = i.val-1+1
    omega)⟩

private def labelNumber {m c K : ℕ} (v : Shape m c K) : ℕ :=
  if v.2.val = 0 then v.1.val else m+2+c*slotRank m v.1+(v.2.val-1)

private theorem label_root {m c K : ℕ} (i : Fin (m+2)) :
    labelNumber (root (spineCounts m c K) i) = i.val := by
  simp [labelNumber,root]

private theorem label_leaf {m c K : ℕ} (i : Fin m)
    (j : Fin (spineCounts m c K (internal i))) :
    labelNumber (leaf (spineCounts m c K) (internal i) j) =
      m+2+c*((alternatingOrder m).symm i).val+j.val := by
  simp [labelNumber,leaf,slotRank_internal]

private theorem leaf_slot {m c K : ℕ} (i : Fin m)
    (j : Fin (spineCounts m c K (internal i))) :
    j.val < c ∧ c*((alternatingOrder m).symm i).val+j.val < K := by
  have bound := j.isLt
  change j.val < extend (canonicalCounts m c K) (internal i) at bound
  rw [extend_internal] at bound
  unfold canonicalCounts Poklukar.Allocation.canonical at bound
  exact ⟨lt_of_lt_of_le bound (min_le_left _ _),by omega⟩

private theorem number_range {m c K : ℕ} (v : Shape m c K) :
    labelNumber v < m+2+K := by
  rcases v with ⟨i,k⟩
  refine Fin.cases ?_ (fun j => ?_) k
  · change labelNumber (root (spineCounts m c K) i) < _
    rw [label_root]
    exact i.isLt.trans_le (Nat.le_add_right _ _)
  · change labelNumber (leaf (spineCounts m c K) i j) < _
    obtain ⟨t,rfl⟩ := leaf_inside i j
    rw [label_leaf]
    have bound := (leaf_slot t j).2
    omega

private theorem slot_unique {c q q' j j' : ℕ} (a : j < c) (b : j' < c)
    (e : c*q+j = c*q'+j') : q = q' ∧ j = j' := by
  have separate {i k r s : ℕ} (hi : i < k) (hr : r < c) :
      c*i+r < c*k+s := by
    have h := Nat.mul_le_mul_left c (show i+1 ≤ k by omega)
    rw [Nat.mul_succ] at h
    omega
  have hq : q = q' := by
    rcases lt_trichotomy q q' with h | h | h
    · exact ((separate (s := j') h a).ne e).elim
    · exact h
    · exact ((separate (s := j) h b).ne e.symm).elim
  subst q'
  omega

private theorem labelNumber_injective {m c K : ℕ} :
    Function.Injective (@labelNumber m c K) := by
  rintro ⟨i,k⟩ ⟨u,v⟩ e
  revert e
  refine Fin.cases ?_ (fun j => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) v
  · change labelNumber (root (spineCounts m c K) i) = labelNumber (root (spineCounts m c K) u) → _
    rw [label_root,label_root]
    intro he
    have : i = u := Fin.ext he
    subst u
    rfl
  · change labelNumber (root (spineCounts m c K) i) = labelNumber (leaf (spineCounts m c K) u l) → _
    obtain ⟨u',rfl⟩ := leaf_inside u l
    rw [label_root,label_leaf]
    have hi := i.isLt
    omega
  · change labelNumber (leaf (spineCounts m c K) i j) = labelNumber (root (spineCounts m c K) u) → _
    obtain ⟨i',rfl⟩ := leaf_inside i j
    rw [label_root,label_leaf]
    have hi := u.isLt
    omega
  · change labelNumber (leaf (spineCounts m c K) i j) = labelNumber (leaf (spineCounts m c K) u l) → _
    obtain ⟨i',rfl⟩ := leaf_inside i j
    obtain ⟨u',rfl⟩ := leaf_inside u l
    rw [label_leaf,label_leaf]
    intro equal
    have diff : c*((alternatingOrder m).symm i').val+j.val =
        c*((alternatingOrder m).symm u').val+l.val := by omega
    obtain ⟨ri,li⟩ := slot_unique (leaf_slot i' j).1 (leaf_slot u' l).1 diff
    have eqI : i' = u' := (alternatingOrder m).symm.injective (Fin.ext ri)
    subst u'
    have eqJ : j = l := Fin.ext li
    subst l
    rfl

theorem count_shape {m c K : ℕ} (budget : K ≤ m*c) :
    Fintype.card (Shape m c K) = m+2+K := by
  change Fintype.card (Vertex (parts (extend (canonicalCounts m c K)))) = _
  rw [card_vertices,sum_extend]
  have eq : (∑ i, canonicalCounts m c K i) = ∑ i : Fin m, Poklukar.Allocation.canonical c K i :=
    (alternatingOrder m).symm.sum_comp _
  rw [eq,Poklukar.Allocation.canonical_sum c K budget]

noncomputable def labels {m c K : ℕ} (budget : K ≤ m*c) :
    Shape m c K ≃ Fin (m+2+K) :=
  let f (v : Shape m c K) : Fin (m+2+K) := ⟨labelNumber v, number_range v⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => labelNumber_injective (congrArg Fin.val h),by rw [Fintype.card_fin,count_shape budget]⟩)

private theorem label_leaf_attachment {m c K : ℕ} (i : Fin m)
    (j : Fin (spineCounts m c K (internal i))) :
    SmallPower.attachment (m+1) c (labelNumber (leaf (spineCounts m c K) (internal i) j)) =
      (internal i).val := by
  rw [label_leaf]
  let rank := (alternatingOrder m).symm i
  have key : (m+2+c*rank.val+j.val-(m+1+1))/c = rank.val := by
    have remainder := (leaf_slot i j).1
    rw [show m+2+c*rank.val+j.val-(m+1+1) = j.val+c*rank.val by omega]
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt remainder),Nat.div_eq_of_lt remainder]
    simp
  unfold SmallPower.attachment
  rw [key]
  have got : alternatingOrder m rank = i := (alternatingOrder m).apply_symm_apply i
  have hrank := rank.isLt
  have hv := congrArg Fin.val got
  change (if rank.val % 2 = 0 then rank.val/2 else m-1-rank.val/2) = i.val at hv
  change (if rank.val % 2 = 0 then rank.val/2+1 else m+1-(rank.val/2+1)) = i.val+1
  by_cases parity : rank.val % 2 = 0 <;> simp only [parity,ite_true,ite_false] at hv ⊢ <;> omega

theorem graph_matches {m c K : ℕ} (x y : Shape m c K) :
    (canonicalGraph m c K).Adj x y ↔
      SmallPower.pathOrLeafEdge (m+1) c (labelNumber x) (labelNumber y) ∨
      SmallPower.pathOrLeafEdge (m+1) c (labelNumber y) (labelNumber x) := by
  rcases x with ⟨i,r⟩
  rcases y with ⟨u,s⟩
  refine Fin.cases ?_ (fun j => ?_) r <;> refine Fin.cases ?_ (fun l => ?_) s
  · change (canonicalGraph m c K).Adj (root _ i) (root _ u) ↔
      SmallPower.pathOrLeafEdge _ _ (labelNumber (root _ i)) (labelNumber (root _ u)) ∨
      SmallPower.pathOrLeafEdge _ _ (labelNumber (root _ u)) (labelNumber (root _ i))
    rw [adj_root_root,label_root,label_root,pathGraph_adj]
    have hi := Nat.le_of_lt_succ i.isLt
    have hu := Nat.le_of_lt_succ u.isLt
    simp only [SmallPower.pathOrLeafEdge,hi,hu,not_lt_of_ge, true_and,false_and,or_false]
  · obtain ⟨u',rfl⟩ := leaf_inside u l
    change (canonicalGraph m c K).Adj (root _ i) (leaf _ (internal u') l) ↔
      SmallPower.pathOrLeafEdge _ _ (labelNumber (root _ i)) (labelNumber (leaf _ (internal u') l)) ∨
      SmallPower.pathOrLeafEdge _ _ (labelNumber (leaf _ (internal u') l)) (labelNumber (root _ i))
    rw [adj_comm,adj_leaf_iff,label_root]
    have low := Nat.le_of_lt_succ i.isLt
    have high : m+1 < labelNumber (leaf (spineCounts m c K) (internal u') l) := by
      rw [label_leaf]
      omega
    have differ : (root (spineCounts m c K) i = root _ (internal u')) ↔ i.val = (internal u').val := by
      constructor
      · intro he
        exact congrArg (fun r : Shape m c K => r.1.val) he
      · intro he
        exact congrArg (root _) (Fin.ext he)
    rw [differ]
    simp only [SmallPower.pathOrLeafEdge,not_le_of_gt high,high,low,not_lt_of_ge low,
      false_and,true_and,or_false,false_or,label_leaf_attachment]
    omega
  · obtain ⟨i',rfl⟩ := leaf_inside i j
    change (canonicalGraph m c K).Adj (leaf _ (internal i') j) (root _ u) ↔
      SmallPower.pathOrLeafEdge _ _ (labelNumber (leaf _ (internal i') j)) (labelNumber (root _ u)) ∨
      SmallPower.pathOrLeafEdge _ _ (labelNumber (root _ u)) (labelNumber (leaf _ (internal i') j))
    rw [adj_leaf_iff,label_root]
    have low := Nat.le_of_lt_succ u.isLt
    have high : m+1 < labelNumber (leaf (spineCounts m c K) (internal i') j) := by
      rw [label_leaf]
      omega
    have differ : (root (spineCounts m c K) u = root _ (internal i')) ↔ u.val = (internal i').val := by
      constructor
      · intro he
        exact congrArg (fun r : Shape m c K => r.1.val) he
      · intro he
        exact congrArg (root _) (Fin.ext he)
    rw [differ]
    simp only [SmallPower.pathOrLeafEdge,not_le_of_gt high,high,low,not_lt_of_ge low,
      false_and,true_and,or_false,false_or,label_leaf_attachment]
    omega
  · obtain ⟨i',rfl⟩ := leaf_inside i j
    obtain ⟨u',rfl⟩ := leaf_inside u l
    change (canonicalGraph m c K).Adj (leaf _ (internal i') j) (leaf _ (internal u') l) ↔
      SmallPower.pathOrLeafEdge _ _ (labelNumber (leaf _ (internal i') j)) (labelNumber (leaf _ (internal u') l)) ∨
      SmallPower.pathOrLeafEdge _ _ (labelNumber (leaf _ (internal u') l)) (labelNumber (leaf _ (internal i') j))
    rw [adj_leaf_iff]
    have n (e : leaf (spineCounts m c K) (internal u') l = root (spineCounts m c K) (internal i')) : False := by
      have he := congrArg (fun z : Shape m c K => z.2.val) e
      change l.val+1 = 0 at he
      omega
    simp only [SmallPower.pathOrLeafEdge]
    rw [label_leaf_attachment i' j,label_leaf_attachment u' l,label_leaf,label_leaf]
    have bi := (internal i').isLt
    have bu := (internal u').isLt
    constructor
    · exact fun h => (n h).elim
    · intro h
      omega

theorem labels_edge {m c K : ℕ} (budget : K ≤ m*c) (x y : Shape m c K) :
    (canonicalGraph m c K).Adj x y ↔
      SmallPower.pathOrLeafEdge (m+1) c (labels budget x).val (labels budget y).val ∨
      SmallPower.pathOrLeafEdge (m+1) c (labels budget y).val (labels budget x).val :=
  graph_matches x y

end SmallPowerLabels
