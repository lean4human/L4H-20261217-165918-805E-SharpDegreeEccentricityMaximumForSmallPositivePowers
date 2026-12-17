import SmallPowerInequalities
import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.LeafTransfer

open SimpleGraph
open SimpleGraph.Poklukar (IsLeafTransfer exists_leaf_transfer dist_of_leaf degree_of_leaf eccentricity)
open D5.S3.Combinatorics.Graph.Distances.Transmission (treePath treePath_isPath edge_distance_of_notMem)
open scoped Classical

namespace SmallPowerTree

variable {V : Type*} {T H : SimpleGraph V}

noncomputable def term [Fintype V] (T : SimpleGraph V) (a b : ℝ) (x : V) : ℝ :=
  (T.degree x : ℝ)^a * (eccentricity T x : ℝ)^b

noncomputable def index [Fintype V] (T : SimpleGraph V) (a b : ℝ) : ℝ :=
  ∑ x, term T a b x

theorem index_iso {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph W}
    (f : T ≃g G) (a b : ℝ) : index T a b = index G a b := by
  unfold index
  apply Fintype.sum_equiv f.toEquiv
  intro x
  change term T a b x = term G a b (f x)
  simp only [term,eccentricity,SimpleGraph.Poklukar.eccent_iso f,f.degree_eq]

private theorem dist_le_ecc [Finite V] (hc : T.Connected) (x y : V) :
    T.dist x y ≤ eccentricity T x := by
  let : Nonempty V := hc.nonempty
  have finiteEcc : T.eccent x ≠ ⊤ :=
    ne_top_of_le_ne_top (connected_iff_ediam_ne_top.mp hc) eccent_le_ediam
  rw [eccentricity,← ENat.toNat_natCast (T.dist x y),(hc x y).coe_dist_eq_edist]
  exact ENat.toNat_le_toNat edist_le_eccent finiteEcc

private theorem ecc_le_diam [Finite V] (hc : T.Connected) (x : V) :
    eccentricity T x ≤ T.diam := by
  let : Nonempty V := hc.nonempty
  exact ENat.toNat_le_toNat eccent_le_ediam (connected_iff_ediam_ne_top.mp hc)

private theorem endpoint_degree [Fintype V] {u v : V} (ht : T.IsTree)
    (hd : T.dist u v = T.diam) (huv : u ≠ v) : T.degree u = 1 := by
  let path := treePath ht u v
  have simple := treePath_isPath ht u v
  have hasNeighbor := path.adj_snd (Walk.not_nil_of_ne huv)
  apply degree_of_leaf (x := path.snd)
  intro w
  constructor
  · intro hw
    have onPath := TreeContact.mem_support_of_adj_diametral_start ht path simple hd hw
    exact ht.isAcyclic.eq_snd_of_adj_start simple hw onPath
  · rintro rfl
    exact hasNeighbor

private theorem resized_degrees [Fintype V] {L : Finset V} {x u p : V}
    (move : IsLeafTransfer T H L u) (xL : x ∉ L) (uL : u ∉ L) (pL : p ∉ L)
    (xu : x ≠ u) (uOne : T.degree u = 1)
    (oldLeaves : ∀ l ∈ L, ∀ v, T.Adj l v ↔ v = x)
    (oldX : ∀ v, T.Adj x v ↔ v = p ∨ v ∈ L) :
    T.degree x = L.card+1 ∧ H.degree x = 1 ∧ H.degree u = L.card+1 ∧
      ∀ v, v ≠ x → v ≠ u → H.degree v = T.degree v := by
  obtain ⟨w,hw,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp uOne
  have wL : w ∉ L := fun hwL => xu ((oldLeaves w hwL u).mp hw.symm).symm
  have adjU (y : V) : T.Adj u y ↔ y = w :=
    ⟨fun h => uniq _ h,fun e => e.symm ▸ hw⟩
  have tx : T.neighborFinset x = insert p L := by
    ext y
    simp [oldX]
  have hx : H.neighborFinset x = {p} := by
    ext y
    rw [mem_neighborFinset,Finset.mem_singleton]
    by_cases hy : y ∈ L
    · rw [H.adj_comm, move.leaf_adj hy]
      simp [xu,show y ≠ p by intro eq; exact pL (eq ▸ hy)]
    · rw [move.adj_surviving xL hy,oldX]
      simp [hy]
  have hu : H.neighborFinset u = insert w L := by
    ext y
    rw [mem_neighborFinset,Finset.mem_insert]
    by_cases hy : y ∈ L
    · rw [H.adj_comm,move.leaf_adj hy]
      simp [hy]
    · rw [move.adj_surviving uL hy,adjU]
      simp [hy]
  refine ⟨by rw [← card_neighborFinset_eq_degree,tx,Finset.card_insert_of_notMem pL],
    by rw [← card_neighborFinset_eq_degree,hx,Finset.card_singleton],
    by rw [← card_neighborFinset_eq_degree,hu,Finset.card_insert_of_notMem wL],?_⟩
  intro v vx vu
  by_cases vL : v ∈ L
  · rw [degree_of_leaf (move.leaf_adj vL),degree_of_leaf (oldLeaves v vL)]
  · apply congrArg Finset.card
    ext y
    simp only [mem_neighborFinset]
    by_cases yL : y ∈ L
    · rw [H.adj_comm,T.adj_comm,move.leaf_adj yL,oldLeaves y yL]
      simp [vx,vu]
    · exact move.adj_surviving vL yL

private theorem keeps_eccentricity [Fintype V] {L : Finset V} {u v : V}
    (move : IsLeafTransfer T H L u) (tree : T.IsTree) (uL : u ∉ L) (vL : v ∉ L)
    (hd : T.dist u v = T.diam) {q : V} (qL : q ∉ L) :
    eccentricity T q ≤ eccentricity H q := by
  unfold eccentricity
  rw [TreeContact.eccent_toNat_eq_max_dist_of_diametral tree hd]
  change max (T.dist q u) (T.dist q v) ≤ eccentricity H q
  rw [← move.dist_surviving qL uL,← move.dist_surviving qL vL]
  exact max_le (dist_le_ecc move.isTree.connected q u) (dist_le_ecc move.isTree.connected q v)

private theorem plus_one_ecc [Fintype V] {L : Finset V} {x u v w : V}
    (tree : T.IsTree) (hd : T.dist u v = T.diam) (uL : u ∉ L) (vL : v ∉ L)
    (wL : w ∈ L) (leaf : ∀ z, T.Adj w z ↔ z = x) :
    eccentricity T w = eccentricity T x+1 := by
  unfold eccentricity
  rw [TreeContact.eccent_toNat_eq_max_dist_of_diametral tree hd,
    TreeContact.eccent_toNat_eq_max_dist_of_diametral tree hd x]
  rw [dist_of_leaf tree.connected leaf (show u ≠ w by intro h; exact uL (h ▸ wL))]
  rw [dist_of_leaf tree.connected leaf (show v ≠ w by intro h; exact vL (h ▸ wL))]
  omega

theorem improvement_of_pendant_transfer [Fintype V] {L : Finset V} {x u v p : V}
    {a b : ℝ} (bpos : 0 < b) (bsmall : b < 1)
    (tree : T.IsTree) (hd : T.dist u v = T.diam) (uv : u ≠ v) (xu : x ≠ u) (xv : x ≠ v)
    (xL : x ∉ L) (uL : u ∉ L) (vL : v ∉ L) (pL : p ∉ L) (leaves : L.Nonempty)
    (oldLeaves : ∀ l ∈ L, ∀ w, T.Adj l w ↔ w = x)
    (oldX : ∀ w, T.Adj x w ↔ w = p ∨ w ∈ L)
    (ratio : T.diam + 1 ≤ 2 * eccentricity T x) :
    ∃ H : SimpleGraph V, H.IsTree ∧ H.maxDegree = T.maxDegree ∧ index T a b < index H a b := by
  obtain ⟨H,move⟩ := exists_leaf_transfer tree L xL uL oldLeaves
  have uDeg := endpoint_degree tree hd uv
  have vDeg := endpoint_degree tree (by simpa only [SimpleGraph.dist_comm] using hd) uv.symm
  obtain ⟨oldXD,newXD,newUD,otherD⟩ := resized_degrees move xL uL pL xu uDeg oldLeaves oldX
  have maxEq : H.maxDegree = T.maxDegree := by
    apply le_antisymm
    · apply maxDegree_le_of_forall_degree_le
      intro w
      rcases eq_or_ne w x with rfl | wx
      · rw [newXD,← uDeg]
        exact T.degree_le_maxDegree u
      rcases eq_or_ne w u with rfl | wu
      · rw [newUD,← oldXD]
        exact T.degree_le_maxDegree x
      rw [otherD w wx wu]
      exact T.degree_le_maxDegree w
    · apply maxDegree_le_of_forall_degree_le
      intro w
      rcases eq_or_ne w x with rfl | wx
      · rw [oldXD,← newUD]
        exact H.degree_le_maxDegree u
      rcases eq_or_ne w u with rfl | wu
      · rw [uDeg,← newXD]
        exact H.degree_le_maxDegree x
      rw [← otherD w wx wu]
      exact H.degree_le_maxDegree w
  let d := T.diam
  let e := eccentricity T x
  let s := L.card
  let pwr := ((s : ℝ)+1)^a
  have epos : 0 < e := (tree.connected.pos_dist_of_ne xu).trans_le (dist_le_ecc tree.connected x u)
  have eBound : e+1 ≤ d := by
    obtain ⟨w,hw⟩ := leaves
    have z := ecc_le_diam tree.connected w
    rw [plus_one_ecc tree hd uL vL hw (oldLeaves w hw)] at z
    exact z
  have uE : eccentricity T u = d := by
    change eccentricity T u = T.diam
    exact le_antisymm (ecc_le_diam tree.connected u) (hd ▸ dist_le_ecc tree.connected u v)
  have vE : eccentricity T v = d := by
    refine le_antisymm (ecc_le_diam tree.connected v) ?_
    change T.diam ≤ eccentricity T v
    rw [← hd,SimpleGraph.dist_comm]
    exact dist_le_ecc tree.connected v u
  have movedDistance (w : V) (hw : w ∈ L) : H.dist w v = d+1 := by
    rw [dist_of_leaf move.isTree.connected (move.leaf_adj hw)
      (show v ≠ w by intro h; exact vL (h ▸ hw)),move.dist_surviving uL vL,hd]
    omega
  have vNew : d+1 ≤ eccentricity H v := by
    obtain ⟨w,hw⟩ := leaves
    rw [← movedDistance w hw,SimpleGraph.dist_comm]
    exact dist_le_ecc move.isTree.connected v w
  have oldXVal : term T a b x = pwr*(e : ℝ)^b := by
    simp [term,oldXD,pwr,s,e]
  have newXVal : (e : ℝ)^b ≤ term H a b x := by
    simp only [term,newXD,Nat.cast_one,Real.one_rpow,one_mul]
    exact Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (keeps_eccentricity move tree uL vL hd xL)) bpos.le
  have oldUVal : term T a b u = (d : ℝ)^b := by simp [term,uDeg,uE]
  have newUVal : pwr*(d : ℝ)^b ≤ term H a b u := by
    unfold term
    rw [newUD,Nat.cast_add,Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (uE ▸ keeps_eccentricity move tree uL vL hd uL)) bpos.le
  have oldVVal : term T a b v = (d : ℝ)^b := by simp [term,vDeg,vE]
  have newVVal : ((d : ℝ)+1)^b ≤ term H a b v := by
    simp only [term,otherD v xv.symm uv.symm,vDeg,Nat.cast_one,Real.one_rpow,one_mul]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast vNew) bpos.le
  have leftLeaves : (∑ w ∈ L, term T a b w) = (s : ℝ)*((e : ℝ)+1)^b := by
    calc
      _ = ∑ _w ∈ L, ((e : ℝ)+1)^b := by
        apply Finset.sum_congr rfl
        intro w hw
        simp [term,degree_of_leaf (oldLeaves w hw),plus_one_ecc tree hd uL vL hw (oldLeaves w hw),e]
      _ = _ := by simp [s,Finset.sum_const,nsmul_eq_mul]
  have rightLeaves : (s : ℝ)*((d : ℝ)+1)^b ≤ ∑ w ∈ L, term H a b w := by
    calc
      _ = ∑ _w ∈ L, ((d : ℝ)+1)^b := by simp [s,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w hw
        simp only [term,degree_of_leaf (move.leaf_adj hw),Nat.cast_one,Real.one_rpow,one_mul]
        have bound := dist_le_ecc move.isTree.connected w v
        rw [movedDistance w hw] at bound
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast bound) bpos.le
  let changed := insert x (insert u (insert v L))
  have yOutside : u ∉ insert v L := by simp [uv,uL]
  have xOutside : x ∉ insert u (insert v L) := by simp [xu,xv,xL]
  have sumParts (J : SimpleGraph V) :
      index J a b = (∑ w ∈ Finset.univ \ changed, term J a b w) + term J a b x +
        term J a b u + term J a b v + ∑ w ∈ L, term J a b w := by
    unfold index
    rw [← Finset.sum_sdiff (Finset.subset_univ changed)]
    simp only [changed,Finset.sum_insert xOutside,Finset.sum_insert yOutside,Finset.sum_insert vL]
    ring
  have rest : (∑ w ∈ Finset.univ \ changed, term T a b w) ≤
      ∑ w ∈ Finset.univ \ changed, term H a b w := by
    apply Finset.sum_le_sum
    intro w hw
    have outside : w ∉ changed := (Finset.mem_sdiff.mp hw).2
    simp only [changed,Finset.mem_insert,not_or] at outside
    unfold term
    rw [otherD w outside.1 outside.2.1]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (keeps_eccentricity move tree uL vL hd outside.2.2.2)) bpos.le) (by positivity)
  have gain := SmallPowerInequalities.transfer_gain (d := d) (x := e) (p := pwr) (s := s)
    (by exact_mod_cast epos) (by exact_mod_cast eBound) (by exact_mod_cast ratio)
    bpos bsmall (by unfold pwr; positivity) (Finset.card_pos.mpr leaves)
  refine ⟨H,move.isTree,maxEq,?_⟩
  rw [sumParts T,sumParts H,oldXVal,oldUVal,oldVVal,leftLeaves]
  nlinarith only [gain,newXVal,newUVal,newVVal,rightLeaves,rest]

private theorem off_path_distance [Fintype V] {u v x : V} {P : T.Walk u v}
    (tree : T.IsTree) (path : P.IsPath) (hd : T.dist u v = T.diam)
    (outside : x ∉ P.support) : T.diam+1 ≤ 2*eccentricity T x := by
  obtain ⟨i,k,_,_,_,contact⟩ := TreeContact.exists_first_contact tree P path x
  have toU := contact (0 : Fin (P.length+1))
  have toV := contact (Fin.last P.length)
  have hp : P.length = T.dist u v :=
    D5.S3.Combinatorics.Graph.Distances.Transmission.path_length_eq_dist tree P path
  have hen : x ≠ P.getVert i := by
    intro eq
    exact outside (eq.symm ▸ P.getVert_mem_support i)
  have pos := tree.connected.pos_dist_of_ne hen
  have one := dist_le_ecc tree.connected x u
  have two := dist_le_ecc tree.connected x v
  have zero : P.getVert ((0 : Fin (P.length+1)) : ℕ) = u := by simp
  have last : P.getVert ((Fin.last P.length) : ℕ) = v := by simp
  rw [zero] at toU
  rw [last] at toV
  simp only [Fin.val_zero,Fin.val_last] at toU toV
  unfold Nat.dist at toU toV
  have bound := Nat.le_of_lt_succ i.isLt
  omega

theorem off_path_improvement [Fintype V] {u v : V} (P : T.Walk u v)
    {a b : ℝ} (hb : 0 < b) (hb1 : b < 1) (tree : T.IsTree) (path : P.IsPath)
    (hd : T.dist u v = T.diam) (offenders : ∃ x, x ∉ P.support ∧ 1 < T.degree x) :
    ∃ H : SimpleGraph V, H.IsTree ∧ H.maxDegree = T.maxDegree ∧ index T a b < index H a b := by
  let : Nonempty V := tree.connected.nonempty
  let C : Finset V := Finset.univ.filter fun x => x ∉ P.support ∧ 1 < T.degree x
  have hC (x : V) : x ∈ C ↔ x ∉ P.support ∧ 1 < T.degree x := by simp [C]
  obtain ⟨z,hz⟩ := offenders
  obtain ⟨x,hx,far⟩ := Finset.exists_max_image C (T.dist · u) ⟨z,(hC z).mpr hz⟩
  obtain ⟨outside,nonleaf⟩ := (hC x).mp hx
  have xu : x ≠ u := fun e => outside (e.symm ▸ P.start_mem_support)
  have xv : x ≠ v := fun e => outside (e.symm ▸ P.end_mem_support)
  have uv : u ≠ v := by
    intro eq
    subst v
    have := ecc_le_diam tree.connected x
    have := dist_le_ecc tree.connected x u
    have := tree.connected.pos_dist_of_ne xu
    simp at hd
    omega
  let Q := treePath tree x u
  let p := Q.snd
  have qPath : Q.IsPath := treePath_isPath tree x u
  have toParent : T.Adj x p := Q.adj_snd (Walk.not_nil_of_ne xu)
  let L := (T.neighborFinset x).erase p
  have inL (w : V) : w ∈ L ↔ w ≠ p ∧ T.Adj x w := by
    simp [L]
  have off (w : V) (hw : w ∈ L) : w ∉ P.support := by
    obtain ⟨wp,adj⟩ := (inL w).mp hw
    intro onSpine
    let segment := P.takeUntil w onSpine
    have segmentPath := path.takeUntil onSpine
    have no : x ∉ segment.reverse.support := by
      simpa only [Walk.support_reverse,List.mem_reverse] using
        (fun member => outside (P.support_takeUntil_subset_support onSpine member))
    have alt : (Walk.cons adj segment.reverse).IsPath :=
      (Walk.cons_isPath_iff adj segment.reverse).mpr ⟨segmentPath.reverse,no⟩
    have eq := (tree.existsUnique_path x u).unique alt qPath
    have wQ : w ∈ Q.support := by
      rw [← eq,Walk.support_cons]
      exact List.mem_cons_of_mem _ segment.reverse.start_mem_support
    exact wp (tree.isAcyclic.eq_snd_of_adj_start qPath adj wQ)
  have leaf (w : V) (hw : w ∈ L) (y : V) : T.Adj w y ↔ y = x := by
    obtain ⟨wp,adj⟩ := (inL w).mp hw
    have no : w ∉ Q.support := fun mem => wp (tree.isAcyclic.eq_snd_of_adj_start qPath adj mem)
    have next := edge_distance_of_notMem tree adj no
    have deg : T.degree w = 1 := by
      by_contra bad
      have large : 1 < T.degree w := by have := adj.degree_pos_right; omega
      have smaller : T.dist w u ≤ T.dist x u := far w ((hC w).mpr ⟨off w hw,large⟩)
      omega
    obtain ⟨p,hp,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp deg
    have px := unique x adj.symm
    exact ⟨fun hy => (unique y hy).trans px.symm,fun e => e.symm ▸ adj.symm⟩
  have xL : x ∉ L := fun e => ((inL x).mp e).2.ne rfl
  have uL : u ∉ L := fun e => off u e P.start_mem_support
  have vL : v ∉ L := fun e => off v e P.end_mem_support
  have pL : p ∉ L := fun e => ((inL p).mp e).1 rfl
  have nonempty : L.Nonempty := by
    apply Finset.card_pos.mp
    have pN := (T.mem_neighborFinset x p).mpr toParent
    change 0 < ((T.neighborFinset x).erase p).card
    rw [Finset.card_erase_of_mem pN,card_neighborFinset_eq_degree]
    omega
  have root (w : V) : T.Adj x w ↔ w = p ∨ w ∈ L := by
    rw [inL]
    by_cases wp : w = p
    · subst w
      simpa using toParent
    · simp [wp]
  exact improvement_of_pendant_transfer hb hb1 tree hd uv xu xv xL uL vL pL nonempty
    leaf root (off_path_distance tree path hd outside)

end SmallPowerTree
