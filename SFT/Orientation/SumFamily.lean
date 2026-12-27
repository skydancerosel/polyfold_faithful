import SFT.Orientation.Family

/-!
# The sum of orientations along families

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.1; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Sections 6.4–6.5.

* `prodOp T S`: the Fredholm operator `T ⊕ S`; `sumRay r r'`: the ray of `(-1)^{dim coker T · ind S} x ⊕ y` for rays of `x`, `y`.
* `coord_detSum`: the coordinate of `x ⊕ y` in a chart with projection `P ⊕ P'` is the product of the coordinates of `x`, `y` with a continuous function which vanishes nowhere.
* **`IsOrn.sum`**: the sum of orientations along `f`, `f'` is an orientation along `f ⊕ f'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Bundle Topology Set Filter

noncomputable section

namespace SFT.Orientation

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']

/-! ## 1. The sum of two rays -/

/-- The Fredholm operator `T ⊕ S`. -/
def prodOp (T : FredholmOp E F) (S : FredholmOp E' F') : FredholmOp (E × E') (F × F') := ⟨T.1.prodMap S.1, isFredholm_prodMap T.1 S.1 T.2 S.2⟩

theorem continuous_prodOp : Continuous fun p : FredholmOp E F × FredholmOp E' F' => prodOp p.1 p.2 :=
  ((ContinuousLinearMap.prodMapL ℝ E F E' F').continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The signed direct sum of two vectors. -/
def vecSum {T : FredholmOp E F} {S : FredholmOp E' F'} (x : DetFiber T) (y : DetFiber S) : DetFiber (prodOp T S) := detSum T.2 S.2 ((show fredholmDet T.1 from x) ⊗ₜ (show fredholmDet S.1 from y))

variable {T : FredholmOp E F} {S : FredholmOp E' F'}

theorem vecSum_smul_smul (a b : ℝ) (x : DetFiber T) (y : DetFiber S) : vecSum (a • x) (b • y) = (a * b) • vecSum x y :=
  (congrArg (detSum T.2 S.2) (TensorProduct.smul_tmul_smul a b (show fredholmDet T.1 from x) (show fredholmDet S.1 from y))).trans (map_smul (detSum T.2 S.2) (a * b) _)

theorem vecSum_ne_zero {x : DetFiber T} {y : DetFiber S} (hx : x ≠ 0) (hy : y ≠ 0) : vecSum x y ≠ 0 := detSum_ne_zero T.2 S.2 hx hy

theorem vecSum_sameRay {x x' : DetFiber T} {y y' : DetFiber S} (hx : x ≠ 0) (hx' : x' ≠ 0) (hy : y ≠ 0) (hy' : y' ≠ 0) (h : SameRay ℝ x x') (h' : SameRay ℝ y y') : SameRay ℝ (vecSum x y) (vecSum x' y') := by
  obtain ⟨a, b, ha, hb, h1⟩ := h.exists_pos hx hx'
  obtain ⟨a', b', ha', hb', h1'⟩ := h'.exists_pos hy hy'
  refine Or.inr (Or.inr ⟨a * a', b * b', mul_pos ha ha', mul_pos hb hb', ?_⟩)
  rw [← vecSum_smul_smul, ← vecSum_smul_smul, h1, h1']

/-- **The sum of two orientations** (rays), by the signed direct sum. -/
def sumRay (r : Or T) (r' : Or S) : Or (prodOp T S) := rayOfNeZero ℝ (vecSum r.someVector r'.someVector) (vecSum_ne_zero r.someVector_ne_zero r'.someVector_ne_zero)

theorem sumRay_ray {x : DetFiber T} {y : DetFiber S} (hx : x ≠ 0) (hy : y ≠ 0) : sumRay (rayOfNeZero ℝ x hx) (rayOfNeZero ℝ y hy) = rayOfNeZero ℝ (vecSum x y) (vecSum_ne_zero hx hy) := by
  refine (ray_eq_iff _ _).2 (vecSum_sameRay (Module.Ray.someVector_ne_zero _) hx (Module.Ray.someVector_ne_zero _) hy ?_ ?_)
  · exact (ray_eq_iff (Module.Ray.someVector_ne_zero _) hx).1 (Module.Ray.someVector_ray _)
  · exact (ray_eq_iff (Module.Ray.someVector_ne_zero _) hy).1 (Module.Ray.someVector_ray _)

/-! ## 2. The coordinate of a sum -/

/-- The vectors `(kᵢ(T), 0)`, `(0, k'ⱼ(S))` of `ker (P T ⊕ P' S)`, projected to the kernel at the centre of the chart. -/
def sumKer (c : LocalDetChart E F) (c' : LocalDetChart E' F') (c'' : LocalDetChart (E × E') (F × F')) (T : E →L[ℝ] F) (S : E' →L[ℝ] F') : Fin (finrank ℝ c.K + finrank ℝ c'.K) → c''.K :=
  Fin.append (fun i => c''.kerProj (c.kerMap T (finBasis ℝ c.K i), 0)) (fun i => c''.kerProj (0, c'.kerMap S (finBasis ℝ c'.K i)))

/-- The constant family of the cokernels. -/
def sumCoker (c : LocalDetChart E F) (c' : LocalDetChart E' F') (c'' : LocalDetChart (E × E') (F × F')) (hP : c''.P = c.P.prodMap c'.P) :
    Fin (finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) + finrank ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F'))) → (F × F') ⧸ LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F') :=
  (Submodule.quotEquivOfEq _ _ (by rw [hP])) ∘ Fin.append (cokerInl c.P c'.P ∘ finBasis ℝ _) (cokerInr c.P c'.P ∘ finBasis ℝ _)

/-- The sum of the frames in the frame of the chart of the sum. -/
theorem linDet_directSumDet_frame (c : LocalDetChart E F) (c' : LocalDetChart E' F') (c'' : LocalDetChart (E × E') (F × F')) (hP : c''.P = c.P.prodMap c'.P)
    (hk : finrank ℝ c''.K = finrank ℝ c.K + finrank ℝ c'.K) (hl : finrank ℝ ((F × F') ⧸ LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F')) = finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) + finrank ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F')))
    {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} (hT : T.IsFredholm) (hS : S.IsFredholm) (h : ‖T - c.T‖ < c.ε) (h' : ‖S - c'.T‖ < c'.ε) (h'' : ‖T.prodMap S - c''.T‖ < c''.ε)
    (e : ((c.P ∘L T).prodMap (c'.P ∘L S) : E × E' →ₗ[ℝ] F × F') = ((c''.P ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')) :
    linDetEquivOfEq e (directSumDet ((c.isGoodLeftProj_of_lt T h).isFredholm_comp hT) ((c'.isGoodLeftProj_of_lt S h').isFredholm_comp hS) (c.frame T h ⊗ₜ c'.frame S h')) =
      (((finBasis ℝ c''.K).reindex (finCongr hk)).det (sumKer c c' c'' T S) *
        (((finBasis ℝ ((F × F') ⧸ LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F'))).reindex (finCongr hl)).det (sumCoker c c' c'' hP))⁻¹) • c''.frame (T.prodMap S) h'' := by
  have fT := (c.isGoodLeftProj_of_lt T h).isFredholm_comp hT
  have fS := (c'.isGoodLeftProj_of_lt S h').isFredholm_comp hS
  have k1 := (congrArg₂ (· + ·) (c.kerEquiv T h).finrank_eq (c'.kerEquiv S h').finrank_eq).trans (finrank_ker_prodMap _ _ fT fS)
  have k2 := (congrArg₂ (· + ·) (cokerCompEquiv (c.isGoodLeftProj_of_lt T h)).symm.finrank_eq (cokerCompEquiv (c'.isGoodLeftProj_of_lt S h')).symm.finrank_eq).trans (finrank_coker_prodMap _ _ fT fS)
  have s1 := directSumDet_wedge fT fS (c.kerFrame_linearIndependent T h) (c.kerEquiv T h).finrank_eq (c.cokerFrame_linearIndependent T h) (cokerCompEquiv (c.isGoodLeftProj_of_lt T h)).symm.finrank_eq
    (c'.kerFrame_linearIndependent S h') (c'.kerEquiv S h').finrank_eq (c'.cokerFrame_linearIndependent S h') (cokerCompEquiv (c'.isGoodLeftProj_of_lt S h')).symm.finrank_eq k1 k2
  have hR : LinearMap.range ((c.P ∘L T).prodMap (c'.P ∘L S) : E × E' →ₗ[ℝ] F × F') = LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F') := by rw [e]; exact (c''.isGoodLeftProj_of_lt _ h'').range_comp
  have s2 := c''.linDetEquivOfEq_wedge_tmul (T.prodMap S) h'' e (Fin.append (kerInl (c.P ∘L T) (c'.P ∘L S) ∘ c.kerFrame T h) (kerInr (c.P ∘L T) (c'.P ∘L S) ∘ c'.kerFrame S h')) k1
    (Fin.append (cokerInl (c.P ∘L T) (c'.P ∘L S) ∘ c.cokerFrame T h) (cokerInr (c.P ∘L T) (c'.P ∘L S) ∘ c'.cokerFrame S h')) k2 hk hl hR
  refine (congrArg (linDetEquivOfEq e) s1).trans (s2.trans ?_)
  refine congrArg₂ (fun u v => (((finBasis ℝ c''.K).reindex (finCongr hk)).det u * (((finBasis ℝ ((F × F') ⧸ LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F'))).reindex (finCongr hl)).det v)⁻¹) • c''.frame (T.prodMap S) h'') ?_ ?_
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [sumKer, Fin.append_left]; rfl
    · simp only [sumKer, Fin.append_right]; rfl
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [sumCoker, Function.comp_apply, Fin.append_left, LocalDetChart.cokerFrame]
      generalize finBasis ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) i = q
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl
    · simp only [sumCoker, Function.comp_apply, Fin.append_right, LocalDetChart.cokerFrame]
      generalize finBasis ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F')) i = q
      induction q using Submodule.Quotient.induction_on with
      | H y => rfl

theorem gammaProj_detSum_of_eq {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} {P : F →L[ℝ] F} {P' : F' →L[ℝ] F'} {P'' : F × F' →L[ℝ] F × F'} (hP : P'' = P.prodMap P') (hT : T.IsFredholm) (hS : S.IsFredholm) (g : IsGoodLeftProj T P)
    (g' : IsGoodLeftProj S P') (hW : (T.prodMap S).IsFredholm) (gW : IsGoodLeftProj (T.prodMap S) P'') (e : ((P ∘L T).prodMap (P' ∘L S) : E × E' →ₗ[ℝ] F × F') = ((P'' ∘L (T.prodMap S) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F'))
    (x : fredholmDet T) (y : fredholmDet S) : gammaProj hW gW (detSum hT hS (x ⊗ₜ y)) = linDetEquivOfEq e (detSum (g.isFredholm_comp hT) (g'.isFredholm_comp hS) (gammaProj hT g x ⊗ₜ gammaProj hS g' y)) := by
  subst hP
  exact gammaProj_detSum hT hS g g' hW gW x y

/-- The function which compares the charts. -/
def sumCoeff (c : LocalDetChart E F) (c' : LocalDetChart E' F') (c'' : LocalDetChart (E × E') (F × F')) (hP : c''.P = c.P.prodMap c'.P)
    (hk : finrank ℝ c''.K = finrank ℝ c.K + finrank ℝ c'.K) (hl : finrank ℝ ((F × F') ⧸ LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F')) = finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) + finrank ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F')))
    (T : E →L[ℝ] F) (S : E' →L[ℝ] F') : ℝ :=
  (-1) ^ (finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) * (finrank ℝ c'.K + finrank ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F')))) *
    (((finBasis ℝ c''.K).reindex (finCongr hk)).det (sumKer c c' c'' T S) * (((finBasis ℝ ((F × F') ⧸ LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F'))).reindex (finCongr hl)).det (sumCoker c c' c'' hP))⁻¹)

theorem sumExp_chart (c : LocalDetChart E F) (c' : LocalDetChart E' F') {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} (h : ‖T - c.T‖ < c.ε) (h' : ‖S - c'.T‖ < c'.ε) :
    sumExp (c.P ∘L T) (c'.P ∘L S) = finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) * (finrank ℝ c'.K + finrank ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F'))) :=
  congrArg₂ (· * ·) (cokerCompEquiv (c.isGoodLeftProj_of_lt T h)).finrank_eq (congrArg₂ (· + ·) (c'.kerEquiv S h').symm.finrank_eq (cokerCompEquiv (c'.isGoodLeftProj_of_lt S h')).finrank_eq)

theorem gammaProj_eq_coord_smul (c : LocalDetChart E F) (hT : ‖T.1 - c.T‖ < c.ε) (x : DetFiber T) : gammaProj T.2 (c.isGoodLeftProj_of_lt T.1 hT) x = c.coord T x • c.frame T.1 hT := by
  have h := c.coordInv_coord (S := T) hT x
  rw [c.coordInv_apply hT] at h
  exact ((LinearEquiv.symm_apply_eq _).1 h).symm

theorem dualVec_smul_self {L : Type*} [AddCommGroup L] [Module ℝ L] (h1 : finrank ℝ L = 1) {v : L} (hv : v ≠ 0) (a : ℝ) : dualVec v (a • v) = a := by
  rw [map_smul, dualVec_self h1 hv, smul_eq_mul, mul_one]

theorem smul_transfer {L M N K : Type*} [AddCommMonoid L] [Module ℝ L] [AddCommMonoid M] [Module ℝ M] [AddCommMonoid N] [Module ℝ N] [AddCommMonoid K] [Module ℝ K] (A : L ⊗[ℝ] M →ₗ[ℝ] N) (q : N ≃ₗ[ℝ] K) {u u' : L} {v v' : M} {w : K}
    {a b s t : ℝ} (hu : u = a • u') (hv : v = b • v') (h : q (A (u' ⊗ₜ v')) = t • w) : q ((s • A) (u ⊗ₜ v)) = (a * b * (s * t)) • w := by
  rw [hu, hv, TensorProduct.smul_tmul_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, h, smul_smul, smul_smul, mul_assoc]

/-- **The coordinate of a sum**: in charts with projections `P`, `P'`, `P ⊕ P'` it is the product of the coordinates with `sumCoeff`. -/
theorem coord_vecSum (c : LocalDetChart E F) (c' : LocalDetChart E' F') (c'' : LocalDetChart (E × E') (F × F')) (hP : c''.P = c.P.prodMap c'.P) (hk hl)
    (hT : T ∈ c.baseSet) (hS : S ∈ c'.baseSet) (hTS : prodOp T S ∈ c''.baseSet) (x : DetFiber T) (y : DetFiber S) :
    c''.coord (prodOp T S) (vecSum x y) = c.coord T x * c'.coord S y * sumCoeff c c' c'' hP hk hl T.1 S.1 := by
  have e : ((c.P ∘L T.1).prodMap (c'.P ∘L S.1) : E × E' →ₗ[ℝ] F × F') = ((c''.P ∘L (T.1.prodMap S.1) : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F') := by rw [hP]; rfl
  have g'' := c''.isGoodLeftProj_of_lt (prodOp T S).1 hTS
  have h1 := gammaProj_detSum_of_eq hP T.2 S.2 (c.isGoodLeftProj_of_lt T.1 hT) (c'.isGoodLeftProj_of_lt S.1 hS) (prodOp T S).2 g'' e x y
  have h2 := linDet_directSumDet_frame c c' c'' hP hk hl T.2 S.2 hT hS hTS e
  have h3 := smul_transfer (s := (-1 : ℝ) ^ sumExp (c.P ∘L T.1) (c'.P ∘L S.1)) _ _ (gammaProj_eq_coord_smul c hT x) (gammaProj_eq_coord_smul c' hS y) h2
  refine (c''.coord_apply hTS _).trans ((congrArg _ (h1.trans h3)).trans ?_)
  rw [sumExp_chart c c' hT hS]
  exact dualVec_smul_self (finrank_fredholmDet (g''.isFredholm_comp (prodOp T S).2)) (c''.frame_ne_zero _ hTS) _

/-! ## 3. The sum of two orientations along families -/

variable {B : Type*} [TopologicalSpace B]

/-- **The sum of orientations**: for orientations `o`, `o'` along `f`, `f'` the rays `o b ⊕ o' b`, by the signed direct sum, are an orientation along `f ⊕ f'`. -/
theorem IsOrn.sum {f : B → FredholmOp E F} (hf : Continuous f) {f' : B → FredholmOp E' F'} (hf' : Continuous f') {o : ∀ b, Or (f b)} (ho : IsOrn f o) {o' : ∀ b, Or (f' b)} (ho' : IsOrn f' o') :
    IsOrn (fun b => prodOp (f b) (f' b)) (fun b => sumRay (o b) (o' b)) := by
  intro b₀
  let c := localDetChartAt (f b₀)
  let c' := localDetChartAt (f' b₀)
  have hb : f b₀ ∈ c.baseSet := mem_baseSet_localDetChartAt _
  have hb' : f' b₀ ∈ c'.baseSet := mem_baseSet_localDetChartAt _
  have g := c.isGoodLeftProj_of_lt (f b₀).1 hb
  have g' := c'.isGoodLeftProj_of_lt (f' b₀).1 hb'
  obtain ⟨c'', hT, hP⟩ := exists_localDetChart_of_proj (prodOp (f b₀) (f' b₀)).2 (isGoodLeftProj_prodMap g g')
  have hb'' : prodOp (f b₀) (f' b₀) ∈ c''.baseSet := by
    change ‖_ - c''.T‖ < c''.ε
    rw [hT, sub_self, norm_zero]
    exact c''.ε_pos
  have := g.finite_coker
  have := g'.finite_coker
  have hk : finrank ℝ c''.K = finrank ℝ c.K + finrank ℝ c'.K := by
    have e : ((c.P ∘L (f b₀).1).prodMap (c'.P ∘L (f' b₀).1) : E × E' →L[ℝ] F × F') = c''.P ∘L (prodOp (f b₀) (f' b₀)).1 := by rw [hP]; rfl
    have h1 := finrank_ker_prodMap (c.P ∘L (f b₀).1) (c'.P ∘L (f' b₀).1) (g.isFredholm_comp (f b₀).2) (g'.isFredholm_comp (f' b₀).2)
    rw [e] at h1
    exact (c''.kerEquiv _ hb'').finrank_eq.trans (h1.symm.trans (congrArg₂ (· + ·) (c.kerEquiv _ hb).symm.finrank_eq (c'.kerEquiv _ hb').symm.finrank_eq))
  have hl : finrank ℝ ((F × F') ⧸ LinearMap.range (c''.P : F × F' →ₗ[ℝ] F × F')) = finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) + finrank ℝ (F' ⧸ LinearMap.range (c'.P : F' →ₗ[ℝ] F')) := by
    rw [hP]
    exact (cokerProdEquiv c.P c'.P).finrank_eq.symm.trans finrank_prod
  obtain ⟨s, hs, h1⟩ := ho.exists_pos hf c hb
  obtain ⟨s', hs', h1'⟩ := ho'.exists_pos hf' c' hb'
  let G : B → ℝ := fun b => sumCoeff c c' c'' hP hk hl (f b).1 (f' b).1
  have hG : ContinuousAt G b₀ := by
    refine continuousAt_const.mul (ContinuousAt.mul ((continuous_basis_det _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)) continuousAt_const)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [sumKer, Fin.append_left]
      exact c''.kerProj.continuous.continuousAt.comp ((((c.continuousAt_kerMap (f b₀).1 hb).comp (f := fun b => (f b).1) (continuous_subtype_val.comp hf).continuousAt).clm_apply continuousAt_const).prodMk continuousAt_const)
    · simp only [sumKer, Fin.append_right]
      exact c''.kerProj.continuous.continuousAt.comp (continuousAt_const.prodMk (((c'.continuousAt_kerMap (f' b₀).1 hb').comp (f := fun b => (f' b).1) (continuous_subtype_val.comp hf').continuousAt).clm_apply continuousAt_const))
  have hG0 : G b₀ ≠ 0 := fun h0 => by
    obtain ⟨-, x, hx, -, -⟩ := h1.self_of_nhds
    obtain ⟨-, y, hy, -, -⟩ := h1'.self_of_nhds
    refine coord_ne_zero' c'' hb'' (vecSum_ne_zero hx hy) ?_
    rw [coord_vecSum c c' c'' hP hk hl hb hb' hb'']
    exact (congrArg _ h0).trans (mul_zero _)
  refine ⟨c'', s * s' * G b₀, mul_ne_zero (mul_ne_zero hs hs') hG0, ?_⟩
  filter_upwards [h1, h1', (continuous_prodOp.comp (hf.prodMk hf')).continuousAt.preimage_mem_nhds (c''.isOpen_baseSet.mem_nhds hb''), (continuousAt_const.mul hG).eventually (lt_mem_nhds (mul_self_pos.2 hG0))] with b h2 h2' h3 h4
  obtain ⟨h5, x, hx, hr, h6⟩ := h2
  obtain ⟨h5', y, hy, hr', h6'⟩ := h2'
  refine ⟨h3, vecSum x y, vecSum_ne_zero hx hy, by rw [hr, hr', sumRay_ray], ?_⟩
  rw [coord_vecSum c c' c'' hP hk hl h5 h5' h3]
  calc (0 : ℝ) < (s * c.coord (f b) x) * (s' * c'.coord (f' b) y) * (G b₀ * G b) := mul_pos (mul_pos h6 h6') h4
    _ = _ := by ring

end SFT.Orientation
