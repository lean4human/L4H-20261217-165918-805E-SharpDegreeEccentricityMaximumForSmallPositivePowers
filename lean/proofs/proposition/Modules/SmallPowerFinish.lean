import Target
import SmallPowerLabels

open SimpleGraph
open Poklukar.Caterpillar
open SmallPowerCaterpillar SmallPowerLabels
open D5.S3.Combinatorics.Graph.Distances.Transmission (treePath treePath_isPath path_length_eq_dist)
open scoped Classical

namespace SmallPowerFinish

private theorem target_index {n : ℕ} (T : SimpleGraph (Fin n)) (a b : ℝ) :
    SmallPower.index T a b = SmallPowerTree.index T a b := rfl

private theorem model_score (m c K n : ℕ) (size : n = m+2+K) (a b : ℝ) :
    SmallPowerTree.index (canonicalGraph m c K) a b = SmallPower.score n (c+2) (m+1) a b := by
  subst n
  rw [canonical_index]
  have cSub : c+2-2 = c := by omega
  have mSub : m+1-1 = m := by omega
  have kSub : m+2+K-1-(m+1) = K := by omega
  unfold SmallPower.score SmallPowerAllocation.score
  simp only [cSub,mSub,kSub,Nat.cast_add,Nat.cast_one]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold SmallPowerAllocation.contribution rankEcc SmallPowerAllocation.canonical
  push_cast
  simp only [Real.rpow_eq_pow]

theorem feasible_example {n delta : ℕ} (hd : 2 ≤ delta) (hsize : delta ≤ n-1) :
    ∃ d, SmallPower.feasible n delta d := by
  let c := delta-2
  let d := n-1-c
  have cb : c ≤ n-3 := by dsimp [c]; omega
  have dpos : 2 ≤ d := by dsimp [d]; omega
  have balance : n-1-d = c := by dsimp [d]; omega
  refine ⟨d,dpos,by dsimp [d]; omega,?_,?_⟩
  · change c ≤ n-1-d
    omega
  · change n-1-d ≤ c*(d-1)
    rw [balance]
    simpa using Nat.mul_le_mul_left c (show 1 ≤ d-1 by omega)

private theorem canonical_degree {m c K : ℕ} (hm : 0 < m) (hfull : c ≤ K) :
    (canonicalGraph m c K).maxDegree = c+2 := by
  apply (maxDegree_extend_iff _).mpr
  refine ⟨fun _ => min_le_left _ _, ?_⟩
  obtain ⟨i,hi⟩ := Poklukar.Allocation.canonical_attains_cap hm hfull
  refine ⟨alternatingOrder m i,?_⟩
  simpa [canonicalCounts] using hi

private theorem matches_transport {n d c : ℕ} {T S : SimpleGraph (Fin n)}
    (f : T ≃g S) (h : SmallPower.matches S (c+2) d) :
    SmallPower.matches T (c+2) d := by
  obtain ⟨label,hl⟩ := h
  refine ⟨f.toEquiv.trans label,fun u v => ?_⟩
  exact (f.map_rel_iff).symm.trans (hl (f u) (f v))

private theorem labeled_realization {m c K n : ℕ} (hm : 0 < m) (full : c ≤ K)
    (budget : K ≤ m*c) (size : n = m+2+K) (a b : ℝ) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = c+2 ∧ T.diam = m+1 ∧
      SmallPower.matches T (c+2) (m+1) ∧ SmallPower.index T a b = SmallPower.score n (c+2) (m+1) a b := by
  subst n
  let label : Shape m c K ≃ Fin (m+2+K) := labels budget
  let T := (canonicalGraph m c K).map label
  let iso : canonicalGraph m c K ≃g T := SimpleGraph.Iso.map label _
  refine ⟨T,iso.isTree_iff.mp (isTree _),?_,?_,?_,?_⟩
  · convert iso.maxDegree_eq.symm.trans (canonical_degree hm full) using 2
  · exact (Poklukar.Classification.diam_iso iso).trans (diameter _ (extend_zero _) (extend_last _))
  · refine ⟨Equiv.refl _,?_⟩
    intro u v
    have h := labels_edge budget (label.symm u) (label.symm v)
    rw [show T.Adj u v ↔ (canonicalGraph m c K).Adj (label.symm u) (label.symm v) from
      (iso.symm.map_rel_iff).symm]
    simpa only [label,Equiv.refl_apply,Equiv.apply_symm_apply,Nat.add_sub_cancel] using h
  · rw [target_index,← SmallPowerTree.index_iso iso]
    exact model_score m c K _ rfl a b

theorem realization {n delta d : ℕ} (f : SmallPower.feasible n delta d) (hd : 2 ≤ delta)
    (a b : ℝ) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = delta ∧ T.diam = d ∧
      SmallPower.matches T delta d ∧ SmallPower.index T a b = SmallPower.score n delta d a b := by
  obtain ⟨lo,hi,full,budget⟩ := f
  let m := d-1
  let c := delta-2
  let K := n-1-d
  have deltaEq : c+2 = delta := by dsimp [c]; omega
  have dEq : m+1 = d := by dsimp [m]; omega
  have nEq : n = m+2+K := by dsimp [m,K]; omega
  have realized := labeled_realization (show 0 < m by dsimp [m]; omega) full
    (show K ≤ m*c by simpa [m,c,K,Nat.mul_comm] using budget) nEq a b
  rwa [deltaEq,dEq] at realized

theorem matches_score {n delta d : ℕ} {T : SimpleGraph (Fin n)} (h : SmallPower.matches T delta d)
    (f : SmallPower.feasible n delta d) (hd : 2 ≤ delta) (a b : ℝ) :
    SmallPower.index T a b = SmallPower.score n delta d a b := by
  obtain ⟨S,_,_,_,⟨s,hs⟩,hscore⟩ := realization f hd a b
  obtain ⟨t,ht⟩ := h
  let iso : T ≃g S := {
    toEquiv := t.trans s.symm
    map_rel_iff' := by
      intro u v
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, ht, hs] }
  rw [target_index,SmallPowerTree.index_iso iso,← target_index]
  exact hscore

private theorem feasible_of_model {n delta m : ℕ} (k : Fin m → ℕ)
    (cap : ∀ i, k i ≤ delta-2) (hit : ∃ i, k i = delta-2)
    (size : m+2+(∑ i, k i) = n) :
    SmallPower.feasible n delta (m+1) := by
  obtain ⟨i,hi⟩ := hit
  have mpos := Nat.zero_lt_of_lt i.isLt
  have full : delta-2 ≤ ∑ j, k j := by
    rw [← hi]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have bound : (∑ j, k j) ≤ m*(delta-2) := by
    calc
      _ ≤ ∑ _j : Fin m, (delta-2) := Finset.sum_le_sum fun j _ => cap j
      _ = _ := by simp
  have eq : n-1-(m+1) = ∑ i, k i := by omega
  refine ⟨by omega,by omega,by rwa [eq],?_⟩
  rw [eq,Nat.add_sub_cancel,Nat.mul_comm]
  exact bound

theorem maximal_tree_exists {n delta : ℕ} (a b : ℝ)
    (available : ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = delta) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = delta ∧
      ∀ S : SimpleGraph (Fin n), S.IsTree → S.maxDegree = delta →
        SmallPower.index S a b ≤ SmallPower.index T a b := by
  classical
  let candidates : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun T => T.IsTree ∧ T.maxDegree = delta
  obtain ⟨T,hT⟩ := available
  obtain ⟨S,hs,top⟩ := Finset.exists_max_image candidates (fun T => SmallPower.index T a b)
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩⟩
  have ok := (Finset.mem_filter.mp hs).2
  exact ⟨S,ok.1,ok.2,fun R hr hd => top R (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,hd⟩)⟩

theorem maximizer_character {n delta : ℕ} {T : SimpleGraph (Fin n)} {a b : ℝ}
    (hd : 2 ≤ delta) (ha : a < 0) (hb : 0 < b) (hb1 : b < 1)
    (tree : T.IsTree) (degree : T.maxDegree = delta)
    (best : ∀ S : SimpleGraph (Fin n), S.IsTree → S.maxDegree = delta →
      SmallPower.index S a b ≤ SmallPower.index T a b) :
    ∃ d, SmallPower.feasible n delta d ∧ SmallPower.matches T delta d ∧
      SmallPower.index T a b = SmallPower.score n delta d a b := by
  let : Nonempty (Fin n) := tree.connected.nonempty
  obtain ⟨u,v,dist⟩ := T.exists_dist_eq_diam
  let P := treePath tree u v
  have path : P.IsPath := treePath_isPath tree u v
  have plen : P.length = T.diam := (path_length_eq_dist tree P path).trans dist
  have leaves : ∀ x ∉ P.support, T.degree x = 1 := by
    intro x hx
    have xu : x ≠ u := fun e => hx (e.symm ▸ P.start_mem_support)
    have pos : 0 < T.degree x := by
      let Q := treePath tree x u
      have adj := Q.adj_snd (Walk.not_nil_of_ne xu)
      exact adj.degree_pos_left
    by_contra fail
    have large : 1 < T.degree x := by omega
    obtain ⟨H,ht,deg,gain⟩ := SmallPowerTree.off_path_improvement (a := a) P hb hb1 tree path dist
      ⟨x,hx,large⟩
    have contradiction := best H ht (deg.trans degree)
    rw [target_index,target_index] at contradiction
    exact (not_lt_of_ge contradiction) gain
  let c := delta-2
  have dc : c+2 = delta := by dsimp [c]; omega
  obtain ⟨m,k,len,⟨iso⟩,cap,hit,total⟩ := Poklukar.Classification.exists_caterpillar_model tree P path plen dist
    (Fintype.card_fin n) (degree.trans dc.symm) leaves
  have size : m+2+(∑ i, k i) = n := by
    have eq := Fintype.card_congr iso.toEquiv
    rw [card_vertices,sum_extend,Fintype.card_fin] at eq
    exact eq
  have f : SmallPower.feasible n delta (m+1) := feasible_of_model k cap hit size
  obtain ⟨S,st,sd,_,sm,ss⟩ := realization f hd a b
  let K := n-1-(m+1)
  have totalK : (∑ i, k i) = K := by dsimp [K]; omega
  have bound := allocation_bound (c := c) ha hb hb1 k cap totalK
  have canonScore := model_score m c K n (by omega) a b
  rw [dc] at canonScore
  have tIndex : SmallPower.index T a b = SmallPowerTree.index (Graph (extend k)) a b := by
    rw [target_index,SmallPowerTree.index_iso iso]
  have scoreEq : SmallPower.index T a b = SmallPower.score n delta (m+1) a b := by
    refine le_antisymm ?_ ?_
    · rw [tIndex,← canonScore]
      exact bound
    · rw [← ss]
      exact best S st sd
  have eq := tIndex.symm.trans (scoreEq.trans canonScore.symm)
  obtain ⟨canon⟩ := allocation_eq_iso (c := c) ha hb hb1 k cap totalK eq
  have mpos : 0 < m := by obtain ⟨i,_⟩ := hit; exact Nat.zero_lt_of_lt i.isLt
  have budget : K ≤ m*c := by
    have p := f.2.2.2
    change K ≤ c*(m+1-1) at p
    simpa [Nat.mul_comm] using p
  let label := labels budget
  have wire := labels_edge (m := m) (c := c) (K := K) budget
  have mySize : m+2+K = n := by omega
  let fwd := (iso.symm.trans canon).toEquiv
  let mark := fwd.trans (label.trans (finCongr mySize))
  refine ⟨m+1,f,⟨mark,?_⟩,scoreEq⟩
  intro u v
  have eqAdj := wire (fwd u) (fwd v)
  have e : (canonicalGraph m c K).Adj (fwd u) (fwd v) ↔ T.Adj u v :=
    (iso.symm.trans canon).map_rel_iff
  rw [e] at eqAdj
  simpa only [mark,label,c,Equiv.trans_apply,finCongr_apply,Fin.val_cast] using eqAdj

end SmallPowerFinish
