import SFT.Building.BuildingTheorem
import SFT.Hamiltonian.HamiltonianExample
import SFT.Invariance.BlockCount

/-!
# The count of blocks for two equal perturbations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.4. If the perturbation does not change, only the constant sphere `c` without a block has index `0` on the level which cannot be shifted: for each other solution the block can be shifted, so its solution space has positive dimension. The count of blocks is the *product count*, and `U = 1`.

* `Building.exists_const`: for each point `q₀` there is a constant sphere with three marked points and with the invariant `sphereInv`.
* **`Building.BlockCount.product c₀`**: the count with weight `1` for the class of `c₀` and `0` for all other buildings.
* **`Building.BlockCount.boundary_product`**: the boundary identity with `C₀ = C₁ = C`, for each count `C` of rigid curves. The boundary points are the pairs of a rigid curve and `c₀` with the empty matching; each occurs once on both sides.
* `Building.BlockCount.isNormalized_product`, `Building.BlockCount.isHol_product`, **`Building.BlockCount.series_product`**: `U = 1`.
* **`exists_blockCount_ellipsoid`**: an example with `H ≠ 0`. So the conditions in `SFT/Invariance/BlockCount.lean` can be satisfied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function
open scoped Manifold ContDiff NNReal
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

namespace Building

/-! ## 1. The constant sphere -/

/-- **A constant sphere with three marked points** and the value `q₀`. -/
theorem exists_const [T2Space Q] [CompactSpace Q] (q₀ : Q) (δ : OrbitsStar H → ℝ) : ∃ c₀ : Building H 3 δ, c₀.data.top = 0 ∧ c₀.inv = sphereInv ∧ ∀ x, c₀.data.u x = q₀ := by
  have : Infinite S2 := Infinite.of_injective zetaS.symm fun z w h => by
    simpa only [zetaS_symm_apply] using congrArg zetaS h
  obtain ⟨P, hP⟩ := Infinite.exists_subset_card_eq S2 3
  have hP' : (P : Set S2).ncard = 3 := by rw [ncard_coe_finset, hP]
  refine ⟨⟨spheres Unit, constData H q₀ P, isBuilding_const q₀ hP'⟩, rfl, ?_, fun _ => rfl⟩
  have hc : ∀ x : (spheres Unit).S, connectedComponent x = univ := fun x => by
    obtain ⟨i, p, rfl⟩ := sp_surj x
    rw [component_sp]
    exact eq_univ_of_forall fun y => ⟨y.2, rfl⟩
  let x₀ : (spheres Unit).S := sp () zeroS
  have h1 : (constData H q₀ (P : Set S2)).partArea univ = 0 := by
    have h2 := constData_area (H := H) q₀ (P := (P : Set S2)) x₀
    rw [BuildingData.area, hc] at h2; exact h2
  have h3 : halfEuler (univ : Set (spheres Unit).S) = 1 := by
    have h4 : ∀ C : ConnectedComponents (spheres Unit).S, C = ConnectedComponents.mk x₀ := fun C => by
      rw [← mk_out C, ConnectedComponents.coe_eq_coe', hc]; exact mem_univ _
    rw [halfEuler, finsum_mem_def, finsum_eq_single _ (ConnectedComponents.mk x₀) fun C hC => absurd (h4 C) hC]
    refine (indicator_of_mem (mem_univ _) _).trans ?_
    obtain ⟨i, p, h⟩ := sp_surj ((ConnectedComponents.mk x₀).out : (spheres Unit).S)
    rw [h]; exact NodedSurface.compWeight_of_simplyConnected (simplyConnected_component i p)
  refine Prod.ext (Prod.ext h1 (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  · change 2 * halfEuler (univ : Set (spheres Unit).S) - (((spheres Unit).nodalPts ∩ univ).ncard : ℤ) - (((∅ ∪ ∅ : Set (spheres Unit).S) ∩ univ).ncard : ℤ) = 2
    rw [h3, nodalPts_spheres, union_empty, empty_inter, ncard_empty]; norm_num
  · change ((sp () '' (P : Set S2)) ∩ univ).ncard = 3
    rw [inter_univ, ncard_image_of_injective _ fun a b h => (sp_inj.1 h).2, hP']
  · exact Multiset.eq_zero_of_forall_notMem fun o ho => by
      obtain ⟨x, hx, -⟩ := (mem_labels finite_empty).1 ho; exact hx
  · exact Multiset.eq_zero_of_forall_notMem fun o ho => by
      obtain ⟨x, hx, -⟩ := (mem_labels finite_empty).1 ho; exact hx

variable {k : ℕ} {δ' : OrbitsStar H → ℝ}

/-- A building with the invariant `sphereInv` has no free punctures. -/
theorem no_ends {β : Building H k δ'} (h : β.inv = sphereInv) : β.data.neg = ∅ ∧ β.data.pos = ∅ := by
  constructor
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : β.data.orbit x ∈ β.inv.2.1 := (mem_labels β.isBuilding.finite_neg).2 ⟨x, hx, rfl⟩
    rw [h] at h1; exact Multiset.notMem_zero _ h1
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 : β.data.orbit x ∈ β.inv.2.2 := (mem_labels β.isBuilding.finite_pos).2 ⟨x, hx, rfl⟩
    rw [h] at h1; exact Multiset.notMem_zero _ h1

theorem deco_eq_nil {bp : orbits H → Q} {β : Building H k δ'} (h : β.inv = sphereInv) (d : Deco bp β) : d.N = [] ∧ d.P = [] := by
  obtain ⟨h1, h2⟩ := no_ends h
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_, List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_⟩
  · have := (d.memN y).1 hy; rw [h1] at this; exact this
  · have := (d.memP y).1 hy; rw [h2] at this; exact this

/-! ## 2. The empty matching -/

section Empty

variable (v u : Building H k δ')

/-- The empty partial matching. -/
def emptyMatching : PMatching v u where
  dom := ∅
  e := ⟨fun z => z.2.elim, fun z => z.2.elim⟩
  orbit z := z.2.elim
  angle z := z.2.elim
  isAngle z := z.2.elim
  lim z := z.2.elim

variable {v u}

theorem eq_emptyMatching (M : PMatching v u) (h : M.dom = ∅) : M = emptyMatching v u := by
  obtain ⟨D, e, o, a, i, l⟩ := M
  obtain rfl : D = ∅ := h
  obtain rfl : e = (emptyMatching v u).e := by ext z; exact z.2.elim
  obtain rfl : a = (emptyMatching v u).angle := funext fun z => z.2.elim
  rfl

variable {bp : orbits H → Q} (d : Deco bp v) (d' : Deco bp u)

theorem freePos_empty : freePos (emptyMatching v u) d = d.P := by
  classical exact List.filter_eq_self.2 fun x _ => decide_eq_true fun z => z.2.elim

theorem freeNeg_empty : freeNeg (emptyMatching v u) d' = d'.N := by
  classical exact List.filter_eq_self.2 fun x _ => decide_eq_true fun z => z.2.elim

theorem pairList_empty : pairList (emptyMatching v u) d = [] := by
  classical exact List.flatMap_eq_nil_iff.2 fun x _ => dif_neg fun ⟨z, _⟩ => z.2.elim

theorem inv_join_empty [T2Space Q] [CompactSpace Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ' o) (hδ' : ∀ o, δ' o < 2 * Real.pi) (hv : v.data.top = 0) (hu : u.data.top = 0) :
    (join hk hδ hδ' hv hu (emptyMatching v u)).inv = v.inv + u.inv := by
  have h0 : (emptyMatching v u).orbits = 0 := Multiset.card_eq_zero.1 ((emptyMatching v u).card_orbits.trans (by change Nat.card (∅ : Set v.data.pos) = 0; simp))
  have h1 := (emptyMatching v u).labels_neg
  have h2 := (emptyMatching v u).labels_pos
  rw [h0, zero_add] at h1 h2
  rw [inv_join, ← h1, ← h2]
  exact Prod.ext rfl (Prod.ext rfl (add_comm _ _))

/-- A sum over the matchings, if one of the two buildings has no ends. -/
theorem finsum_mem_empty {V : Type*} [AddCommMonoid V] (h : ∀ M : PMatching v u, M.dom = ∅) (S : Set (PMatching v u)) (f : PMatching v u → V) [Decidable (emptyMatching v u ∈ S)] :
    ∑ᶠ M ∈ S, f M = if emptyMatching v u ∈ S then f (emptyMatching v u) else 0 := by
  classical
  rw [finsum_mem_def, finsum_eq_single _ (emptyMatching v u) fun M hM => absurd (eq_emptyMatching M (h M)) hM, indicator_apply]

theorem endsGood_of_inv {t : Invariants H} (h1 : AllGood (v.inv + t).2.1) (h2 : AllGood (v.inv + t).2.2) : EndsGood v := fun x hx => by
  rcases hx with hx | hx
  · exact h2 _ (Multiset.mem_add.2 (Or.inl ((mem_labels v.isBuilding.finite_pos).2 ⟨x, hx, rfl⟩)))
  · exact h1 _ (Multiset.mem_add.2 (Or.inl ((mem_labels v.isBuilding.finite_neg).2 ⟨x, hx, rfl⟩)))

end Empty

/-! ## 3. The product count -/

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

namespace BlockCount

variable {c₀ : Building H 3 (δ.δ 0).δ} (hi : c₀.inv = sphereInv)

theorem inv_of_iso (hi : c₀.inv = sphereInv) {β : Building H 3 (δ.δ 0).δ} (h : Nonempty (Iso c₀ β)) : β.inv = sphereInv := (inv_iso h.some le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans hi

open Classical in
/-- **The product count**: only the constant sphere without a block, with weight `1`. -/
def product (par : orbits H → ZMod 2) (bp : orbits H → Q) (hi : c₀.inv = sphereInv) : BlockCount δ par bp where
  σ β _ := if Nonempty (Iso c₀ β) then 1 else 0
  iso {β γ} f d d' _ _ _ := if_congr ⟨fun ⟨e⟩ => ⟨e.trans f.symm⟩, fun ⟨e⟩ => ⟨e.trans f⟩⟩ rfl rfl
  renumber β d d' _ := by
    split_ifs with hd
    · obtain ⟨h1, h2⟩ := deco_eq_nil (inv_of_iso hi hd) d
      obtain ⟨h1', h2'⟩ := deco_eq_nil (inv_of_iso hi hd) d'
      rw [h1, h2, h1', h2', Weyl.koszul_eq, Weyl.koszulExp_self _ (by simp), Weyl.χ_zero, one_mul]
    · rw [mul_zero]
  rotate β d d' x o _ _ hx _ _ _ := by
    by_cases hd : Nonempty (Iso c₀ β)
    · obtain ⟨h1, h2⟩ := no_ends (inv_of_iso hi hd)
      rw [h1, h2] at hx
      exact (hx.elim id id : x ∈ (∅ : Set _)).elim
    · rw [if_neg hd, mul_zero]
  marks β d hd := by
    rw [← ncard_mark, inv_of_iso hi (ite_ne_right_iff.1 hd).1]; rfl
  even β d hd := by
    obtain ⟨h1, h2⟩ := deco_eq_nil (inv_of_iso hi (ite_ne_right_iff.1 hd).1) d
    rw [h1, h2]; rfl
  finite C := (finite_singleton c₀.toCl).subset fun z ⟨⟨d, hd⟩, _⟩ => by
    exact ((toCl_eq_iff.2 (ite_ne_right_iff.1 hd).1).trans (toCl_out z)).symm

theorem product_σ_of {β : Building H 3 (δ.δ 0).δ} (h : Nonempty (Iso c₀ β)) (d : Deco bp β) : (product par bp hi).σ β d = 1 := by
  classical exact if_pos h

theorem product_σ_of_not {β : Building H 3 (δ.δ 0).δ} (h : ¬ Nonempty (Iso c₀ β)) (d : Deco bp β) : (product par bp hi).σ β d = 0 := by
  classical exact if_neg h

theorem inv_of_product_ne {β : Building H 3 (δ.δ 0).δ} {d : Deco bp β} (h : (product par bp hi).σ β d ≠ 0) : β.inv = sphereInv := by
  by_contra h1
  exact h (product_σ_of_not hi (fun h2 => h1 (inv_of_iso hi h2)) d)

theorem isNormalized_product (ht : c₀.data.top = 0) : (product par bp hi).IsNormalized c₀ where
  top := ht
  inv := hi
  one := product_σ_of hi ⟨Iso.refl c₀⟩
  only β d h _ := by
    by_contra h1
    exact h (product_σ_of_not hi h1 d)

theorem isHol_product : (product par bp hi).IsHol := fun _ _ h => Or.inl (inv_of_product_ne hi h)

variable (hN : H.IsNondegenerate)

/-- **The boundary identity for the product count**: the pair (rigid curve `v` below, `c₀` above) and the pair (`c₀` below, `v` above) have the same signed weight, since the matching is empty. -/
theorem boundary_product (C : RigidCount δ par bp) : BlockBoundaryIdentity hN C (product par bp hi) C := fun i gi gi' d d' _ => by
  classical
  refine Eq.trans (finsum_congr fun x => ?_) (finsum_comp_equiv (Equiv.prodComm (ClOne δ) (ClOne δ)) (f := fun x : ClOne δ × ClOne δ => ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | (joinOut x M).inv = i},
        (wt x.1.1.out * wt x.2.1.out * faceSign M (d x M) (d' x M) par * C.σ _ (d' x M) * (product par bp hi).σ _ (d x M)) • joinWord M (d x M) (d' x M) (vars hN par)))
  obtain ⟨z, s⟩ := x
  change _ = ∑ᶠ M ∈ {M : PMatching s.1.out z.1.out | (joinOut (s, z) M).inv = i},
        (wt s.1.out * wt z.1.out * faceSign M (d (s, z) M) (d' (s, z) M) par * C.σ _ (d' (s, z) M) * (product par bp hi).σ _ (d (s, z) M)) • joinWord M (d (s, z) M) (d' (s, z) M) (vars hN par)
  by_cases hs : Nonempty (Iso c₀ s.1.out)
  swap
  · refine (finsum_mem_eq_zero_of_forall_eq_zero fun M _ => ?_).trans (finsum_mem_eq_zero_of_forall_eq_zero fun M _ => ?_).symm
    · change (_ * (product par bp hi).σ s.1.out _ * _) • _ = _
      rw [product_σ_of_not hi hs, mul_zero, zero_mul, zero_smul]
    · rw [product_σ_of_not hi hs, mul_zero, zero_smul]
  have hsi := inv_of_iso hi hs
  obtain ⟨sn, sp⟩ := no_ends hsi
  have e1 : ∀ M : PMatching z.1.out s.1.out, M.dom = ∅ := fun M => eq_empty_of_forall_notMem fun y hy => eq_empty_iff_forall_notMem.1 sn _ (M.e ⟨y, hy⟩).2
  have e2 : ∀ M : PMatching s.1.out z.1.out, M.dom = ∅ := fun M => eq_empty_of_forall_notMem fun y _ => eq_empty_iff_forall_notMem.1 sp _ y.2
  refine (finsum_mem_empty e1 _ _).trans (Eq.trans ?_ (finsum_mem_empty e2 _ _).symm)
  have j1 : (joinOut (z, s) (emptyMatching z.1.out s.1.out)).inv = z.1.out.inv + s.1.out.inv := inv_join_empty _ _ _ _ _
  have j2 : (joinOut (s, z) (emptyMatching s.1.out z.1.out)).inv = z.1.out.inv + s.1.out.inv := (inv_join_empty _ _ _ _ _).trans (add_comm _ _)
  simp only [mem_ofPred_eq, j1, j2]
  split_ifs with h
  swap
  · rfl
  have hg : EndsGood z.1.out := endsGood_of_inv (t := s.1.out.inv) (by rw [h]; exact gi) (by rw [h]; exact gi')
  have key : ∀ (a b : Deco bp z.1.out) (a' b' : Deco bp s.1.out),
      (wt z.1.out * wt s.1.out * faceSign (emptyMatching z.1.out s.1.out) a a' par * (product par bp hi).σ _ a' * C.σ _ a) • joinWord (emptyMatching z.1.out s.1.out) a a' (vars hN par) =
      (wt s.1.out * wt z.1.out * faceSign (emptyMatching s.1.out z.1.out) b' b par * C.σ _ b * (product par bp hi).σ _ b') • joinWord (emptyMatching s.1.out z.1.out) b' b (vars hN par) := fun a b a' b' => by
    obtain ⟨n1, p1⟩ := deco_eq_nil hsi a'
    obtain ⟨n2, p2⟩ := deco_eq_nil hsi b'
    have nd : ∀ a : Deco bp z.1.out, (a.P ++ a.N).Nodup := fun a => List.nodup_append.2 ⟨a.nodupP, a.nodupN, fun x hx y hy hxy =>
      Set.disjoint_left.1 z.1.out.isBuilding.neg_pos ((a.memN y).1 hy) (hxy ▸ (a.memP x).1 hx)⟩
    have f1 : faceSign (emptyMatching z.1.out s.1.out) a a' par = 1 := by
      rw [faceSign, pairList_empty, freePos_empty, freeNeg_empty, n1, p1]
      simp only [List.map_nil, List.nil_append, List.append_nil]
      rw [← List.map_append, Weyl.koszul_eq, Weyl.koszulExp_self _ ((nd a).map Sum.inl_injective), Weyl.χ_zero]
    have f2 : faceSign (emptyMatching s.1.out z.1.out) b' b par = 1 := by
      rw [faceSign, pairList_empty, freePos_empty, freeNeg_empty, n2, p2]
      simp only [List.map_nil, List.nil_append, List.append_nil]
      rw [← List.map_append, Weyl.koszul_eq, Weyl.koszulExp_self _ ((nd b).map Sum.inr_injective), Weyl.χ_zero]
    have w1 : joinWord (emptyMatching z.1.out s.1.out) a a' (vars hN par) = Weyl.word (vars hN par) (goodWord z.1.out a.N) (goodWord z.1.out a.P) := by
      rw [joinWord, freePos_empty, freeNeg_empty, n1, p1]; rfl
    have w2 : joinWord (emptyMatching s.1.out z.1.out) b' b (vars hN par) = Weyl.word (vars hN par) (goodWord z.1.out b.N) (goodWord z.1.out b.P) := by
      rw [joinWord, freePos_empty, freeNeg_empty, n2, p2]
      change Weyl.word _ (_ ++ []) (_ ++ []) = _
      rw [List.append_nil, List.append_nil]
    have hw : C.σ _ b • Weyl.word (vars hN par) (goodWord z.1.out b.N) (goodWord z.1.out b.P) = C.σ _ a • Weyl.word (vars hN par) (goodWord z.1.out a.N) (goodWord z.1.out a.P) := C.deco.smul_word_indep hN hg a b
    rw [f1, f2, w1, w2, product_σ_of hi hs, product_σ_of hi hs, mul_one, mul_one, mul_one, mul_one, mul_comm (wt s.1.out), mul_smul, mul_smul _ (C.σ _ b), hw]
  exact key _ _ _ _

/-- **`U = 1`** for the product count. -/
theorem series_product (ht : c₀.data.top = 0) {K : ℝ≥0} (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (hK : (product par bp hi).toDecoWeight.PeriodBound K) :
    (product par bp hi).series hN (wt c₀)⁻¹ dec hK = 1 := by
  refine Weyl.WHat.ext fun m => ?_
  rw [Weyl.WHat.one_apply]
  by_cases h0 : m = 0
  · rw [h0, if_pos rfl]; exact series_zero hN (isNormalized_product hi ht) dec hK
  · rw [if_neg h0]
    by_contra h1
    obtain ⟨β, d, h2, h3⟩ := exists_of_series_ne _ hN _ h1
    refine h0 (monInv_injective ?_)
    rw [monInv_zero]
    exact add_right_cancel ((h3.symm.trans (inv_of_product_ne hi h2)).trans (zero_add _).symm)

end BlockCount

end Building

open Building Ellipsoid BuildingDisks NodedSurface in
/-- **An example with `H ≠ 0`**: for the contact form of an irrational ellipsoid there are weights of rigid curves with `H ≠ 0` and a count of blocks which satisfies the boundary identity and is normalized. -/
theorem exists_blockCount_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (par : orbits (ellSH hb) → ZMod 2) (bp : orbits (ellSH hb) → S3) (C : RigidCount δ par bp) (B : BlockCount δ par bp) (c₀ : Building (ellSH hb) 3 (δ.δ 0).δ)
      (dec : ∀ α : Building (ellSH hb) 3 (δ.δ 0).δ, Deco bp α), C.hamiltonian (isNondegenerate_ell hb hirr) dec ≠ 0 ∧ BoundaryIdentity (isNondegenerate_ell hb hirr) C ∧
        BlockBoundaryIdentity (isNondegenerate_ell hb hirr) C B C ∧ B.IsNormalized c₀ ∧ B.IsHol := by
  obtain ⟨δ, par, bp, C, dec, -, h1, h2, -⟩ := exists_rigidCount_ellipsoid hb hirr
  obtain ⟨c₀, ht, hi, -⟩ := exists_const (H := ellSH hb) (bp (planeOrbit hb)) (δ.δ 0).δ
  exact ⟨δ, par, bp, C, BlockCount.product par bp hi, c₀, dec, h2, h1, BlockCount.boundary_product hi _ C, BlockCount.isNormalized_product hi ht, BlockCount.isHol_product hi⟩

end SFT
