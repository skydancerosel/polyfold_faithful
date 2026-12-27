import SFT.Invariance.BlockSigns

/-!
# Signs of the linearized branches with a product rule for the signed counts

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8, 2.2 and 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15 and 18.

In `OrientationSigns` the product rule relates the sign of each operator at a building with two floors to the signs of the operators at the floors, for all variations of the building with its pieces. The algebra needs only the signed counts. The structure `CountSigns` has the product rule for the signed counts, in the form in which it is used for the rigid blocks (`IsProductCount`).

* **`CountSigns R 𝒰 Λ par bp`**: signs at the rigid curves and at the boundary points, with the product rule for the signed counts and the vanishing sum over the boundary points;
* **`OrientationSigns.toCountSigns`**: `OrientationSigns` give `CountSigns` with the same signs, the same counts and the same Hamiltonian;
* `CountSigns.boundaryIdentityAt`, `CountSigns.boundaryIdentity`: the boundary identity;
* **`CountSigns.hamiltonian_mul_self`**: `H H = 0`;
* `CountSigns.ofNoRigid`: the conditions can be satisfied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-! ## 1. The signs -/

variable (R 𝒰 Λ par bp) in
/-- **The orientations of the solutions as signs of the linearized branches, with a product rule for the signed counts.** The fields `sgn`, `unit`, `natural`, `renumber`, `rotate` are those of `BranchSigns`, at the rigid curves and at the boundary points of the solution spaces of dimension one.

* `product`: let `v` (below) and `u` (above) be rigid curves, `M` a partial matching of the positive ends of `v` with the negative ends of `u`, not empty, and `d`, `d'` decorations which fit to `M`. For a decoration of the joined building with the free ends in the order `P_u P_v'`, `N_u' N_v` the signed count of the branches is `- faceSign M d d'` times the product of the signed counts at `u` and at `v`. The factor is explained at `IsProductSign`, where the rule is stated for the single operators.
* `stokes`: the signed number of the boundary points in a class is zero, see `IsBoundarySumZero`. -/
structure CountSigns extends BranchSigns R Λ par bp fun α => IsRigid R 𝒰 Λ α ∨ IsFace R 𝒰 Λ α where
  product : ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), IsRigid R 𝒰 Λ v → IsRigid R 𝒰 Λ u → M.dom.Nonempty → Fits M d d' → IsProductCount Λ Λ Λ par sgn sgn sgn (-1) hv hu M d d'
  stokes : IsBoundarySumZero 𝒰 Λ par sgn

section Compare

variable (S : OrientationSigns R 𝒰 Λ par bp) (h : ConsistentPerturbation R 𝒰 Λ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)

include h hR hF in
/-- **The product rule for the single operators gives the product rule for the signed counts.** -/
theorem OrientationSigns.isProductCount (hadd : IndexAdditive R) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) (hM : M.dom.Nonempty) (hd : Fits M d d') :
    IsProductCount Λ Λ Λ par S.sgn S.sgn S.sgn (-1) hv hu M d d' := by
  classical
  have hα := (isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩
  have hP := h.isCountable hR hF
  obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
  obtain ⟨x, rfl, -⟩ := h.exists_level hR hF hα.1.1 hx
  obtain ⟨N, φ, hφ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  obtain ⟨𝒜⟩ := SFT.Fredholm.exists_ambient J (hφ.linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ))
  obtain ⟨𝒥, h𝒥, T, xb, Tb, 𝔤, -, h1, h2, -, -⟩ := h.exists_branch_product hR hF 𝒜 hα.1.1 hx
  obtain ⟨f⟩ := buildingClass_eq.1 (hx.symm.trans (buildingClass_bld T T.mem).symm)
  obtain ⟨bv, bu, fv, fu, e, hne, hall, eN, eP, hs⟩ := S.product hv hu M d d' rv ru hM hd 𝒜 T xb Tb 𝔤 h1 h2 ⟨f⟩
  let Sb : ∀ b, Op R (xb b) → ℚ := update (update (fun _ _ => 0) bv (S.sgn (xb bv) (Tb bv) (d.map fv))) bu (S.sgn (xb bu) (Tb bu) (d'.map fu))
  have hbu : Sb bu = S.sgn (xb bu) (Tb bu) (d'.map fu) := update_self _ _ _
  have hbv : Sb bv = S.sgn (xb bv) (Tb bv) (d.map fv) := (update_of_ne hne _ _).trans (update_self _ _ _)
  have h3 := h.branchSum_mul hR hF h2 h1 hα.1.1 hx hne hall (-1 * faceSign M d d' par) (S.sgn x T e) Sb fun L hL Lb hLb hr => by rw [hbu, hbv]; exact hs L hL Lb hLb hr
  rw [hbu, hbv] at h3
  exact fun {_ _ _} => S.toBranchSigns.isProductCount_of_join hP hF hv hu M d d' (Or.inr hα)
    (fun f f' => (S.toBranchSigns.count_eq hP hF (Or.inl rv) (Deco.Along.map f d)).symm.trans (S.toBranchSigns.count_eq hP hF (Or.inl rv) (Deco.Along.map f' d)))
    (fun f f' => (S.toBranchSigns.count_eq hP hF (Or.inl ru) (Deco.Along.map f d')).symm.trans (S.toBranchSigns.count_eq hP hF (Or.inl ru) (Deco.Along.map f' d'))) fv fu ⟨f⟩ e eN eP h3

include h hR hF in
/-- **`OrientationSigns` give `CountSigns`** with the same signs. -/
def OrientationSigns.toCountSigns (hadd : IndexAdditive R) : CountSigns R 𝒰 Λ par bp where
  toBranchSigns := S.toBranchSigns
  product hv hu M d d' rv ru hM hd := S.isProductCount h hR hF hadd hv hu M d d' rv ru hM hd
  stokes := S.stokes

/-- The counts of the rigid curves are the same. -/
theorem OrientationSigns.toCountSigns_rigidCount (hn : 2 ≤ n) (hadd : IndexAdditive R) (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (hp : IndOdd R par bp) : (S.toCountSigns h hR hF hadd).rigidCount h hn hR hF hc hN hp = S.rigidCount h hn hR hF hc hN hp := rfl

/-- The Hamiltonians are the same. -/
theorem OrientationSigns.toCountSigns_hamiltonian (S : OrientationSigns R 𝒰 Λ (czParity J) bp) (hn : 2 ≤ n) (hadd : IndexAdditive R) (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : (S.toCountSigns h hR hF hadd).hamiltonian h hn hR hc hN dec = S.hamiltonian h hn hR hc hN dec := rfl

end Compare

namespace CountSigns

variable (S : CountSigns R 𝒰 Λ par bp) (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F)
  (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α)

/-! ## 2. The term of a boundary point -/

open Classical in
/-- **The term of a boundary point** `α`: its signed count times the word of its ends, for a decoration of `α`; `0` if `α` is not a boundary point or if an end lies over a bad orbit. -/
def faceTerm (α : Building H 3 (δ.δ 0).δ) : Weyl.W (vars hN par) :=
  if IsFace R 𝒰 Λ α ∧ EndsGood α then S.count α (dec α) • Weyl.word (vars hN par) (goodWord α (dec α).N) (goodWord α (dec α).P) else 0

include h hR hF in
/-- The term does not depend on the decoration. -/
theorem faceTerm_eq {α : Building H 3 (δ.δ 0).δ} (hα : IsFace R 𝒰 Λ α) (hg : EndsGood α) (d : Deco bp α) : S.faceTerm hN dec α = S.count α d • Weyl.word (vars hN par) (goodWord α d.N) (goodWord α d.P) := by
  have h1 := (S.weight (h.isCountable hR hF) hF).smul_word_indep hN hg d (dec α)
  rw [S.weight_apply (h.isCountable hR hF) hF (Or.inr hα), S.weight_apply (h.isCountable hR hF) hF (Or.inr hα)] at h1
  rw [faceTerm, if_pos ⟨hα, hg⟩, h1]

include h hR hF in
/-- **The term at an object over the boundary point.** -/
theorem faceTerm_eq_branchSum {α : Building H 3 (δ.δ 0).δ} (hα : IsFace R 𝒰 Λ α) (hg : EndsGood α) {x : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} (f : Building.Iso α (T.bld (R.S.A.X.PObj.levelVal 1 x))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    S.faceTerm hN dec α = branchSum R Λ (S.sgn x T e) • Weyl.word (vars hN par) (goodWord _ e.N) (goodWord _ e.P) := by
  have h1 : Deco.Along f (e.map f.symm) e := (Deco.Along.map f.symm e).symm
  rw [S.faceTerm_eq h hR hF hN dec hα hg (e.map f.symm), S.count_eq (h.isCountable hR hF) hF (Or.inr hα) h1, goodWord_congr h1.orbits.1.symm, goodWord_congr h1.orbits.2.symm]

include h hR hF in
theorem faceTerm_iso {α β : Building H 3 (δ.δ 0).δ} (f : Building.Iso α β) : S.faceTerm hN dec α = S.faceTerm hN dec β := by
  have hg : EndsGood β ↔ EndsGood α := by rw [endsGood_iff (dec α), endsGood_iff (dec β), cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt]
  by_cases hα : IsFace R 𝒰 Λ α ∧ EndsGood α
  · have h1 := Deco.Along.map f (dec α)
    rw [S.faceTerm_eq h hR hF hN dec (hα.1.iso f) (hg.2 hα.2) ((dec α).map f), S.faceTerm_eq h hR hF hN dec hα.1 hα.2 (dec α), S.count_iso (h.isCountable hR hF) hF (Or.inr hα.1) h1, goodWord_congr h1.orbits.1, goodWord_congr h1.orbits.2]
  · rw [faceTerm, faceTerm, if_neg hα, if_neg fun h3 => hα ⟨h3.1.iso f.symm, hg.1 h3.2⟩]

include h hR hF in
/-- **The term of a joined building** of two rigid curves `v` (below), `u` (above): `- faceSign` times the product of the signed counts of the curves, times the word of the free ends. -/
theorem faceTerm_join (hadd : IndexAdditive R) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (rv : IsRigid R 𝒰 Λ v) (ru : IsRigid R 𝒰 Λ u) (M : PMatching v u) (hM : M.dom.Nonempty)
    (hg : EndsGood (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) (d : Deco bp v) (d' : Deco bp u) (hd : Fits M d d') :
    S.faceTerm hN dec (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) = (-1 * faceSign M d d' par * S.count u d' * S.count v d) • joinWord M d d' (vars hN par) := by
  have hα := (OrientationSigns.isFace_join_iff h hR hF hadd hv hu rv.2.1 ru.2.1 M hM).2 ⟨rv, ru⟩
  obtain ⟨x, T, ⟨f⟩⟩ := h.exists_triv hR hF hα.1.1
  obtain ⟨xv, Tv, ⟨fv⟩⟩ := h.exists_triv hR hF rv.1.1
  obtain ⟨xu, Tu, ⟨fu⟩⟩ := h.exists_triv hR hF ru.1.1
  obtain ⟨e, eN, eP, he⟩ := S.product hv hu M d d' rv ru hM hd T Tv Tu fv fu ⟨f⟩
  rw [S.faceTerm_eq_branchSum h hR hF hN dec hα hg f e, he, ← S.count_eq (h.isCountable hR hF) hF (Or.inl rv) (Deco.Along.map fv d), ← S.count_eq (h.isCountable hR hF) hF (Or.inl ru) (Deco.Along.map fu d')]
  congr 1
  have h4 : ∀ {w : Building H 3 (δ.δ 0).δ} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
  rw [joinWord, h4 e.N, h4 e.P, eN, eP, List.filterMap_append, List.filterMap_append, ← h4, ← h4, ← h4, ← h4]

/-! ## 3. The boundary identity -/

include h hR hF in
/-- **The sum of the terms of the boundary points of a class is zero.** -/
theorem sum_faceTerm (a : BClass H) (ha : a.IsConn) (g1 : AllGood a.1.2.2.1) (g2 : AllGood a.1.2.2.2) : ∑ᶠ z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out}, Building.wt z.1.out • S.faceTerm hN dec z.1.out = 0 := by
  classical
  rcases isEmpty_or_nonempty {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} with he | ⟨⟨z₀⟩⟩
  · exact finsum_of_isEmpty _
  have hm : a.1.2.1 = 0 := by rw [← z₀.2.1]; exact cls_mark.2 z₀.2.2.2.2
  have hg : ∀ z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out}, EndsGood z.1.out := fun z => (endsGood_iff (dec _)).2 (by rw [z.2.1]; exact ⟨g1, g2⟩)
  obtain ⟨LN, hLN⟩ := Quot.exists_rep a.1.2.2.1
  obtain ⟨LP, hLP⟩ := Quot.exists_rep a.1.2.2.2
  choose x T f using fun z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} => h.exists_triv hR hF z.2.2.1.1
  have he : ∀ z, ∃ e : Deco bp ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))), e.N.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LN ∧ e.P.map ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).data.orbit = LP := fun z => by
    have h1 : ((T z).bld (R.S.A.X.PObj.levelVal 1 (x z))).cls = a := (cls_iso (f z).some le_rfl (δ.δ 0).pos (δ.δ 0).lt).trans z.2.1
    obtain ⟨d, -, h2, h3⟩ := Deco.exists_order (dec _) (LN := LN) (LP := LP) ((congrArg (fun a : BClass H => a.1.2.2.1) h1).trans hLN.symm) ((congrArg (fun a : BClass H => a.1.2.2.2) h1).trans hLP.symm)
    exact ⟨d, h2, h3⟩
  choose e heN heP using he
  -- all words are the same
  let W : Weyl.W (vars hN par) := Weyl.word (vars hN par) (LN.filterMap toGood) (LP.filterMap toGood)
  have h1 : ∀ z, S.faceTerm hN dec z.1.out = branchSum R Λ (S.sgn (x z) (T z) (e z)) • W := fun z => by
    have h4 : ∀ {w : Building H 3 (δ.δ 0).δ} (L : List w.dom.S), goodWord w L = (L.map w.data.orbit).filterMap toGood := fun L => by rw [List.filterMap_map]; rfl
    rw [S.faceTerm_eq_branchSum h hR hF hN dec z.2.2 (hg z) (f z).some (e z), h4, h4, heN, heP]
  by_cases hodd : OddOnce par a.1.2.2.1 ∧ OddOnce par a.1.2.2.2
  · have h2 := S.stokes a ⟨ha, ⟨g1, hodd.1⟩, g2, hodd.2⟩ hm LN LP x T e fun z => ⟨f z, heN z, heP z⟩
    have h3 : ∀ z : {z : Cl H 3 (δ.δ 0).δ // z.out.cls = a ∧ IsFace R 𝒰 Λ z.out}, Building.wt z.1.out • S.faceTerm hN dec z.1.out = (Building.wt z.1.out * branchSum R Λ (S.sgn (x z) (T z) (e z))) • W := fun z => by rw [h1, smul_smul]
    rw [finsum_congr h3, ← finsum_smul, h2, zero_smul]
  · -- an odd orbit is repeated: the word is zero
    have h2 : W = 0 := by
      by_contra h2
      have h3 := (Weyl.word_ne_zero_iff _ _).1 h2
      have e1 : (LN : Multiset (OrbitsStar H)) = a.1.2.2.1 := hLN
      have e2 : (LP : Multiset (OrbitsStar H)) = a.1.2.2.2 := hLP
      refine hodd ⟨?_, ?_⟩
      · rw [← e1]; exact oddOnce_of_count (e1 ▸ g1) fun g hg => (count_lawful _ _ inferInstance inferInstance _ _).le.trans (h3 g hg).1
      · rw [← e2]; exact oddOnce_of_count (e2 ▸ g2) fun g hg => (count_lawful _ _ inferInstance inferInstance _ _).le.trans (h3 g hg).2
    exact finsum_eq_zero_of_forall_eq_zero fun z => by rw [h1, h2, smul_zero, smul_zero]

/-- **The boundary identity** for the signed counts of the rigid curves. -/
theorem boundaryIdentityAt (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) : BoundaryIdentityAt hN (S.rigidCount h hn hR hF hc hN hp) dec := by
  classical
  have hfs : ∀ a : BClass H, ∀ z : Cl H 3 (δ.δ 0).δ, z ∈ joinClasses δ a → S.faceTerm hN dec z.out ≠ 0 → z.out.cls = a ∧ IsFace R 𝒰 Λ z.out := fun a z hz h1 => ⟨hz.1, (by_contra fun h2 => h1 (if_neg h2) : IsFace R 𝒰 Λ z.out ∧ EndsGood z.out).1⟩
  refine boundaryIdentityAt_of_sum dec (S.faceTerm hN dec) (fun α β ⟨f⟩ => S.faceTerm_iso h hR hF hN dec f) (fun x cv cu M hM g1 g2 => ?_) (fun a _ _ _ => (OrientationSigns.finite_faces h hn hR hF hc hN a).subset fun z hz => hfs a z hz.1 hz.2) fun a ha g1 g2 => ?_
  · by_cases hr : IsRigid R 𝒰 Λ x.1.1.out ∧ IsRigid R 𝒰 Λ x.2.1.out
    · rw [S.rigidCount_apply h hn hR hF hc hN hp hr.1, S.rigidCount_apply h hn hR hF hc hN hp hr.2]
      exact S.faceTerm_join h hR hF hN dec hadd x.1.2 x.2.2 hr.1 hr.2 M hM ((endsGood_iff (dec _)).2 ⟨g1, g2⟩) _ _ (RigidCount.fits_fitTo _ _ M)
    · have h1 : S.faceTerm hN dec (joinOut x M) = 0 := if_neg fun h2 => hr ((OrientationSigns.isFace_join_iff h hR hF hadd x.1.2 x.2.2 cv cu M hM).1 h2.1)
      rw [h1]
      rcases not_and_or.1 hr with h2 | h2
      · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, zero_smul]
      · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, zero_mul, zero_smul]
  · rw [← S.sum_faceTerm h hR hF hN dec a ha g1 g2, finsum_subtype_eq_finsum_cond (fun z : Cl H 3 (δ.δ 0).δ => z.out.cls = a ∧ IsFace R 𝒰 Λ z.out) (f := fun z => Building.wt z.out • S.faceTerm hN dec z.out)]
    refine finsum_mem_inter_support_eq' _ (joinClasses δ a) {z | z.out.cls = a ∧ IsFace R 𝒰 Λ z.out} fun z hz => ⟨fun h1 => hfs a z h1 fun h2 => hz ?_, fun h1 => ⟨h1.1, ?_⟩⟩
    · change _ • _ = _
      rw [h2, smul_zero]
    · obtain ⟨x, hv, hu, M, ⟨e⟩⟩ := OrientationSigns.exists_isJoin_of_isFace h hR hF h1.2
      exact ⟨x, hv.2.1, hu.2.1, (isJoin_join (hk := le_rfl) (hδ := (δ.δ 0).pos) (δ.δ 0).lt x.1.2 x.2.2 hv.2.1 hu.2.1 M).iso e⟩

/-- **`H H = 0`** for the Hamiltonian of a consistent perturbation. The Hamiltonian does not depend on the decorations `dec`. -/
theorem hamiltonian_mul_self_of_parity (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) : (S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec * (S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec = 0 :=
  RigidCount.hamiltonian_mul_self_of_at (S.boundaryIdentityAt h hn hR hF hN dec hc hp hadd) dec

/-- **`D = [H, ·]` is a differential.** -/
theorem D_D (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) (f : Weyl.W (vars hN par)) :
    Weyl.W.D ((S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec) (Weyl.W.D ((S.rigidCount h hn hR hF hc hN hp).hamiltonian hN dec) f) = 0 :=
  RigidCount.D_D_of_at (S.boundaryIdentityAt h hn hR hF hN dec hc hp hadd) dec f

include dec in
/-- **The boundary identity for all decorations which fit.** -/
theorem boundaryIdentity (hc : ModuliCompact δ) (hp : IndOdd R par bp) (hadd : IndexAdditive R) : BoundaryIdentity hN (S.rigidCount h hn hR hF hc hN hp) := by
  intro a ha g1 g2 d d' hd
  refine Eq.trans (finsum_congr fun x => finsum_mem_congr rfl fun M hM => ?_) (S.boundaryIdentityAt h hn hR hF hN dec hc hp hadd a ha g1 g2)
  by_cases hr : IsRigid R 𝒰 Λ x.1.1.out ∧ IsRigid R 𝒰 Λ x.2.1.out
  · have hg : EndsGood (joinOut x M) := (endsGood_iff (dec _)).2 (by rw [hM.2]; exact ⟨g1, g2⟩)
    have key : ∀ (e : Deco bp x.1.1.out) (e' : Deco bp x.2.1.out), Fits M e e' → (wt x.1.1.out * wt x.2.1.out * (-1) * faceSign M e e' par * S.count _ e' * S.count _ e) • joinWord M e e' (vars hN par) = (wt x.1.1.out * wt x.2.1.out) • S.faceTerm hN dec (joinOut x M) := fun e e' he => by
      rw [show S.faceTerm hN dec (joinOut x M) = _ from S.faceTerm_join h hR hF hN dec hadd x.1.2 x.2.2 hr.1 hr.2 M hM.1 hg e e' he, smul_smul]
      congr 1; ring
    rw [S.rigidCount_apply h hn hR hF hc hN hp hr.1, S.rigidCount_apply h hn hR hF hc hN hp hr.2, S.rigidCount_apply h hn hR hF hc hN hp hr.1, S.rigidCount_apply h hn hR hF hc hN hp hr.2]
    exact (key _ _ (hd x M)).trans (key _ _ (RigidCount.fits_fitTo _ _ M)).symm
  · rcases not_and_or.1 hr with h2 | h2
    · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, mul_zero, zero_smul, zero_smul]
    · rw [S.rigidCount_zero h hn hR hF hc hN hp h2, S.rigidCount_zero h hn hR hF hc hN hp h2, mul_zero, mul_zero, zero_mul, zero_mul, zero_smul, zero_smul]

include dec hn hR in
/-- **`H H = 0`** for a consistent perturbation of `∂̄_J̃` with signs of its linearized branches which satisfy the product rule for the signed counts. -/
theorem hamiltonian_mul_self (S : CountSigns R 𝒰 Λ (czParity J) bp) (hc : ModuliCompact δ) : S.hamiltonian h hn hR hc hN dec * S.hamiltonian h hn hR hc hN dec = 0 :=
  S.hamiltonian_mul_self_of_parity h hn hR _ hN dec hc _ (indexAdditive hn hR (isTameFredholm_rep hn hR).1)

/-! ## 4. The conditions can be satisfied -/

include h hR hF in
/-- **No rigid curves**: then there are no boundary points, and the conditions on the signs are satisfied. For cases with rigid curves see `OrientationSigns.ofNoFaces`. -/
def ofNoRigid (hadd : IndexAdditive R) (h1 : ∀ α, ¬ IsRigid R 𝒰 Λ α) : CountSigns R 𝒰 Λ par bp := (OrientationSigns.ofNoRigid h hR hF hadd h1).toCountSigns h hR hF hadd

end CountSigns

/-- **`H H = 0`** for the perturbation which is the result of the induction over the classes. -/
theorem PerturbationData.hamiltonian_mul_self_of_count {𝒟 : BClass H → ClassData δ} (h : PerturbationData R 𝒟) (S : CountSigns R (unionU 𝒟) (unionΛ 𝒟) (czParity J) bp) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hc : ModuliCompact δ)
    (hN : H.IsNondegenerate) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : S.hamiltonian (h.consistent hn hR) hn hR hc hN dec * S.hamiltonian (h.consistent hn hR) hn hR hc hN dec = 0 :=
  S.hamiltonian_mul_self (h.consistent hn hR) hn hR hN dec hc

end SFT
