import SFT.Orientation.MapIso

/-!
# The orientation of the linearized operator of a map does not depend on the embedding

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

The linearized operator of a map `(a, u)` to `ℝ × Q` is written with a proper embedding `Φ : Q → ℝ^ι` and extensions of `J̃` and of the tangential projection. `Φ'` is another embedding, with other extensions. The two bundles `(a, u)^* T(ℝ × Q)` are isomorphic by
`(r, TΦ v) ↦ (r, TΦ' v)`. If the map is not holomorphic, the two operators agree under this isomorphism only up to a compact operator.

* `exists_tanChange`: a smooth family of linear maps which extends `(r, TΦ v) ↦ (r, TΦ' v)`.
* `tanBun`: the isomorphism of the bundles, with bounded derivatives at the ends. `lim_tanBun`: in the frames of the periodic orbits it tends to the identity.
* **`mapOr_embed`**: it takes the orientation of the operator for `Φ` to the one for `Φ'`. `exists_mapOr_embed`: the same with the values of the isomorphisms.
* **`exists_mapOr_iso_embed`**: isomorphisms of surfaces and another embedding.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop tanMap)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {Φ : Q → ι → ℝ} {Φ' : Q → ι' → ℝ} (𝒜 : Ambient J Φ) (𝒜' : Ambient J Φ')

namespace Orientation

/-! ## 1. The change of the tangent vectors -/

include 𝒜 𝒜' in
/-- **A smooth extension of `(r, TΦ v) ↦ (r, TΦ' v)`** to the ambient spaces. -/
theorem exists_tanChange : ∃ C : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ), ContDiff ℝ ∞ C ∧ ∀ q r v, C (Φ q) (r, tanMap E Φ q v) = (r, tanMap E Φ' q v) := by
  obtain ⟨F, hF, h1⟩ := exists_contDiff_extension 𝒜.emb 𝒜'.emb.contMDiff
  refine ⟨fun y => (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).prod (fderiv ℝ F y ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)), ?_, fun q r v => Prod.ext rfl ?_⟩
  · have h2 : ContDiff ℝ ∞ fun y => fderiv ℝ F y ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ) := (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    have h3 : (fun y => (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).prod (fderiv ℝ F y ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) = fun y => ContinuousLinearMap.inl ℝ ℝ (ι' → ℝ) ∘L ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) + ContinuousLinearMap.inr ℝ ℝ (ι' → ℝ) ∘L (fderiv ℝ F y ∘L ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)) :=
      funext fun y => ContinuousLinearMap.ext fun w => Prod.ext (by simp) (by simp)
    rw [h3]; exact contDiff_const.add (contDiff_const.clm_comp h2)
  · have d1 : HasFDerivAt F (fderiv ℝ F (Φ q)) (Φ q) := (hF.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have d2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q) := ((𝒜.emb.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    have d3 := d1.hasMFDerivAt.comp q d2
    rw [show F ∘ Φ = Φ' from funext h1] at d3
    exact congrArg (fun L : E →L[ℝ] (ι' → ℝ) => L v) (d3.mfderiv.symm : (fderiv ℝ F (Φ q)).comp (tanMap E Φ q) = tanMap E Φ' q)

/-- The maps of `exists_tanChange`. -/
def tanChange : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ) := (exists_tanChange 𝒜 𝒜').choose

lemma contDiff_tanChange : ContDiff ℝ ∞ (tanChange 𝒜 𝒜') := (exists_tanChange 𝒜 𝒜').choose_spec.1

lemma tanChange_apply (q : Q) (r : ℝ) (v : E) : tanChange 𝒜 𝒜' (Φ q) (r, tanMap E Φ q v) = (r, tanMap E Φ' q v) := (exists_tanChange 𝒜 𝒜').choose_spec.2 q r v

lemma aP_tan (q : Q) (r : ℝ) (v : E) : 𝒜.aP (Φ q) (r, tanMap E Φ q v) = (r, tanMap E Φ q v) := by
  change SFT.idProd (𝒜.pr (Φ q)) _ = _
  rw [SFT.idProd_apply, 𝒜.pr_tan]

lemma exists_aP (q : Q) (w : ℝ × (ι → ℝ)) : ∃ v : E, 𝒜.aP (Φ q) w = (w.1, tanMap E Φ q v) := by
  obtain ⟨v, hv⟩ := 𝒜.pr_mem q w.2
  refine ⟨v, ?_⟩
  change SFT.idProd (𝒜.pr (Φ q)) _ = _
  rw [SFT.idProd_apply, hv]

lemma aK_tan (q : Q) (r : ℝ) (v : E) : 𝒜.aK (Φ q) (r, tanMap E Φ q v) = ((J.Jtilde q (r, v)).1, tanMap E Φ q (J.Jtilde q (r, v)).2) := by
  change 𝒜.A (Φ q) (𝒜.aP (Φ q) _) = _
  rw [aP_tan, 𝒜.ext_A]

lemma aK_aP' (q : Q) (w : ℝ × (ι → ℝ)) : 𝒜.aK (Φ q) (𝒜.aP (Φ q) w) = 𝒜.aK (Φ q) w := 𝒜.aK_aP w

/-- **The frame over a periodic orbit** is taken to the frame for the other embedding. -/
theorem tanChange_oG {P : PeriodicOrbit E Q} {ψ : SpecialCoord J (stdCS (n - 1))} (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) (r : ℝ) (v : SumV (GWMemoir.StdE (n - 1))) :
    tanChange 𝒜 𝒜' (Φ (ψ.loop (r : S¹))) (𝒜.aP (Φ (ψ.loop (r : S¹))) (oG 𝒜 P ψ r v)) = oG 𝒜' P ψ r v := by
  have h0 : (P.k * 0 + r : ℝ) = r := by ring
  rw [aP_oG 𝒜 hP hψ, oG, oG, SFT.Fredholm.orbG_apply 𝒜 hP hψ, SFT.Fredholm.orbG_apply 𝒜' hP hψ, h0]
  exact tanChange_apply 𝒜 𝒜' _ _ _

/-! ## 2. The isomorphism of the bundles -/

variable {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) {ℓ m : ℕ}

lemma contDiff_tanP : ContDiff ℝ ∞ fun y => tanChange 𝒜 𝒜' y ∘L 𝒜.aP y := (contDiff_tanChange 𝒜 𝒜').clm_comp 𝒜.contDiff_aP

/-- **`(r, TΦ v) ↦ (r, TΦ' v)`** along the map. -/
def tanBun : BunMap (mapBundle 𝒜 h) (mapBundle 𝒜' h) where
  G y := tanChange 𝒜 𝒜' (Φ (u y)) ∘L 𝒜.aP (Φ (u y))
  coeff := h.coeff 𝒜 (contDiff_tanP 𝒜 𝒜')
  cplx y _ v := by
    change tanChange 𝒜 𝒜' _ (𝒜.aP _ (𝒜.aK _ v)) = 𝒜'.aK _ (tanChange 𝒜 𝒜' _ (𝒜.aP _ v))
    obtain ⟨w, hw⟩ := exists_aP 𝒜 (u y) v
    rw [← aK_aP' 𝒜 (u y) v, hw, tanChange_apply, aK_tan, aK_tan, aP_tan, tanChange_apply]
  lim x hx hΓ := by
    obtain ⟨φ, h1, h2⟩ := h.lim_node 𝒜 hx hΓ
    exact ⟨φ, h1, fun k m _ => h2 (contDiff_tanP 𝒜 𝒜') k m⟩
  pair x y hxy := by rw [h.pair x y hxy]

/-- The values of the isomorphism on the tangent vectors. -/
lemma tanBun_apply (y : X.S) (r : ℝ) (v : E) : (tanBun 𝒜 𝒜' h).G y (r, tanMap E Φ (u y) v) = (r, tanMap E Φ' (u y) v) :=
  (congrArg (tanChange 𝒜 𝒜' (Φ (u y))) (aP_tan 𝒜 (u y) r v)).trans (tanChange_apply 𝒜 𝒜' _ _ _)

theorem isInv_tanBun : BunMap.IsInv (tanBun 𝒜 𝒜' h) (tanBun 𝒜' 𝒜 h) := fun y _ v hv => by
  obtain ⟨w, hw⟩ := exists_aP 𝒜 (u y) v
  rw [← hv, mapBundle_P, hw, tanBun_apply, tanBun_apply]

/-! ## 3. The orientations -/

variable {𝒜 𝒜' h} {𝒪 : OrbitData W J a u} (L : LimFrames 𝒜 h 𝒪) (L' : LimFrames 𝒜' h 𝒪)

/-- The frames for the two embeddings have the same model. -/
def LimFrames.embIso : EndIso L.pf L'.pf where
  γ _ := .refl ℝ _
  chart x := (L'.chart x).trans (L.chart x).symm
  cx x v := by
    change (L.Θ x).J₀.J v = (L'.Θ x).J₀.J v
    rw [L.cx, L'.cx]
  loop x t v := by
    change (L.Θ x).loop.1 t v = (L'.Θ x).loop.1 t v
    rw [L.loop, L'.loop]

/-- **In the frames the isomorphism tends to the identity.** -/
theorem lim_tanBun : (L.embIso L').Lim (tanBun 𝒜 𝒜' h) := fun x k m => by
  have hW : (L.Θ x).x ∈ W.pts := Or.inl (L.at_x x ▸ x.2)
  have hφ : (L'.Θ x).φ = (L.Θ x).φ := (L'.chart x).trans (L.chart x).symm
  have hx : (L'.Θ x).x = (L.Θ x).x := (L'.at_x x).trans (L.at_x x).symm
  have b2 : BddEnd fun p => (L'.Θ x).Λ' (X.polar (L.Θ x).φ p) := by have := (L'.Θ x).bdd' (hx ▸ hW); rwa [hφ] at this
  have a1 : Asy (fun m => W.w m (L.Θ x).x) (fun p => (L.Θ x).Λ (X.polar (L.Θ x).φ p)) fun p => oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2) :=
    ⟨(L.Θ x).bdd hW, bddEnd_loop (LimFrames.smooth_rate (contDiff_oG (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (LimFrames.oG_per x), L.limG x⟩
  have a2 : Asy (fun m => W.w m (L.Θ x).x) (fun p => (L'.Θ x).Λ' (X.polar (L.Θ x).φ p)) fun p => oL 𝒜' (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2) :=
    ⟨b2, bddEnd_loop (LimFrames.smooth_rate (contDiff_oL (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜') (𝒪.sk x)) (LimFrames.oL_per x), fun k m => by have := L'.limL x k m; rwa [L'.at_x, L'.chart, ← L.at_x x, ← L.chart x] at this⟩
  have h1 := (𝒪.end_ x).end_
  have a3 : Asy (fun m => W.w m (L.Θ x).x) (fun p => (tanBun 𝒜 𝒜' h).G (X.polar (L.Θ x).φ p)) fun p => tanChange 𝒜 𝒜' (Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * p.2 : ℝ) : S¹))) ∘L 𝒜.aP (Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * p.2 : ℝ) : S¹))) := by
    have h2 := (h1.asy_emb 𝒜 (h.eventually x.1).2).comp_loop (w := fun t => Φ ((𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * t : ℝ) : S¹))) (𝒜.emb.contMDiff.comp h1.smooth).contDiff (fun t => congrArg Φ (h1.per t)) (contDiff_tanP 𝒜 𝒜')
    rwa [← L.at_x x, ← L.chart x] at h2
  obtain ⟨s, hs⟩ := (L.Θ x).exists_ge ((L.Θ x).isOpen.mem_nhds (L.mem x))
  refine ((a2.comp (a3.comp a1)).cls k m).congr (s₁ := s) fun p hp => ?_
  ext v
  change _ - oL 𝒜' _ _ _ (tanChange 𝒜 𝒜' _ (𝒜.aP _ (oG 𝒜 _ _ _ v))) = _ - v
  have h3 : (𝒪.γ x).1 ((𝒪.ε x * (𝒪.P x).k * p.2 : ℝ) : S¹) = (𝒪.ψ x).loop ((𝒪.sk x * p.2 : ℝ) : S¹) := by rw [𝒪.hψ x]; rfl
  rw [h3, tanChange_oG 𝒜 𝒜' (𝒪.end_ x).reeb (𝒪.isFor x), oL_oG 𝒜' (𝒪.end_ x).reeb (𝒪.isFor x)]
  rfl

variable {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

theorem ors_embIso (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : (L.embIso L').ors hℓ (L.ends hU hk) = L'.ends hU hk := funext fun x =>
  (glue_mapE_refl hk _ _ ((L.cx x).trans (L'.cx x).symm) ((L.loop x).trans (L'.loop x).symm) ((L.embIso L').w_eq m x) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

variable (𝒜 𝒜' h) [Fintype W.Γ] [DecidableEq W.Γ] (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hn : l.Nodup) (hn' : ∀ x, x ∈ l)

omit [Fintype W.Γ] [DecidableEq W.Γ] in
/-- The term of order zero of the change of the embedding decays at the ends. -/
theorem decays_tanBun (𝒪 : OrbitData W J a u) : DecaysTo W ((tanBun 𝒜 𝒜' h).term (mapTerm 𝒜 a u) (mapTerm 𝒜' a u)) :=
  (lim_tanBun (LimFrames.nonempty 𝒜 h 𝒪).some (LimFrames.nonempty 𝒜' h 𝒪).some).decays (isZeroOrder_mapTerm 𝒜 h) (isZeroOrder_mapTerm 𝒜' h)

/-- **Another embedding gives the same orientation.** -/
theorem mapOr_embed : glue (BunMap.near_crF (m := m) (hB := isMatched_mapBundle 𝒜 h) (hB' := isMatched_mapBundle 𝒜' h) (hℓ := hℓ) (isInv_tanBun 𝒜 𝒜' h) (isInv_tanBun 𝒜' 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (isZeroOrder_mapTerm 𝒜' h)
    (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (exists_mapFrame 𝒜' h 𝒪.hasOrbitEnds) (decays_tanBun 𝒜 𝒜' h 𝒪)) (mapOr 𝒜 h hℓ hU hn hn') = mapOr 𝒜' h hℓ hU hn hn' := by
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h 𝒪
  obtain ⟨L'⟩ := LimFrames.nonempty 𝒜' h 𝒪
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜' h) (hℓ := hℓ) (m := m) (𝓕 := L'.pf) (N := fun _ => univ) fun _ => univ_mem
  have h2 := (mapOr_spec 𝒜 h hℓ hU hn hn' L 𝒞).compare (h' := isCxMatched_mapBundle 𝒜' h) (hA' := isZeroOrder_mapTerm 𝒜' h) (hE' := exists_mapFrame 𝒜' h 𝒪.hasOrbitEnds) (isInv_tanBun 𝒜 𝒜' h) (isInv_tanBun 𝒜' 𝒜 h) (lim_tanBun L L') 𝒞'
  rw [ors_embIso L L' hℓ hU] at h2
  exact eq_mapOr 𝒜' h hℓ hU hn hn' L' 𝒞' h2

/-- **The same with the values of the isomorphisms.** They are the composition with a linear map `g_y`, which is `(r, TΦ v) ↦ (r, TΦ' v)` on the tangent vectors. -/
theorem exists_mapOr_embed : ∃ (g : X.S → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ)) (S : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜' h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)
      (T : ((mapBundle 𝒜 h).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜' h).sp ℓ hℓ) m) (hN : Near S T (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m) (floorSec 𝒜' h 𝒪.hasOrbitEnds hℓ m)),
      (∀ y r v, g y (r, tanMap E Φ (u y) v) = (r, tanMap E Φ' (u y) v)) ∧ (∀ v y, sev (isMatched_mapBundle 𝒜' h) (hℓ.trans (Nat.le_succ ℓ)) m y (S v) = g y (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v)) ∧
      (∀ ξ y, (mapBundle 𝒜' h).ev hℓ m y (T ξ) = g y ∘L (mapBundle 𝒜 h).ev hℓ m y ξ) ∧ glue hN (mapOr 𝒜 h hℓ hU hn hn') = mapOr 𝒜' h hℓ hU hn hn' :=
  ⟨(tanBun 𝒜 𝒜' h).G, _, _, _, tanBun_apply 𝒜 𝒜' h, fun v y => BunMap.secMap_apply _ v y, fun ξ y => BunMap.formMap_apply _ ξ y, mapOr_embed 𝒜 𝒜' h hℓ hU hn hn'⟩

/-! ## 4. Isomorphisms of surfaces and another embedding -/

section Iso

variable {Y : NodedSurface} {e : X.Iso Y} {W' : EndSystem Y} (hc : CompatOn e W W') {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y))
  (h' : W'.IsSmoothCylMap J.Jtilde a' u') {𝒪' : OrbitData W' J a' u'} [Fintype W'.Γ] [DecidableEq W'.Γ] (hU' : 𝒪'.Uses 𝔉 m)

/-- **Isomorphisms of surfaces and another embedding preserve the orientations of the linearized operators.** The map `(a, u)` is written with `Φ`, the map `(a', u')` with `Φ'`, and `(a, u) = (a' + c, u') ∘ e` with a locally constant `c`. There are isomorphisms `S` and `T` of the domains and
of the targets with `(S s)(e(y)) = g_y s(y)` and `(T ξ)(e(y)) (Te v) = g_y (ξ(y) v)`, where `g_y (r, TΦ v) = (r, TΦ' v)`. They take one operator to the other up to a compact operator, and the orientation of the first to the one of the second. -/
theorem exists_mapOr_iso_embed {l' : List W'.Γ} (e₁ : l' = l.map (along_map hc 𝒜 hl ha hu h h').pt) (hm : l'.Nodup) (hm' : ∀ x, x ∈ l') :
    ∃ (g : X.S → ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι' → ℝ)) (S : (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m ≃L[ℝ] (sec (isMatched_mapBundle 𝒜' h') (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)
      (T : ((mapBundle 𝒜 h).sp ℓ hℓ) m ≃L[ℝ] ((mapBundle 𝒜' h').sp ℓ hℓ) m) (hN : Near S T (floorSec 𝒜 h (𝒪'.pull hc 𝒜 hl ha hu h h').hasOrbitEnds hℓ m) (floorSec 𝒜' h' 𝒪'.hasOrbitEnds hℓ m)),
      (∀ y ∉ W.pts, ∀ r v, g y (r, tanMap E Φ (u y) v) = (r, tanMap E Φ' (u y) v)) ∧
      (∀ v y, sev (isMatched_mapBundle 𝒜' h') (hℓ.trans (Nat.le_succ ℓ)) m (e.φ y) (S v) = g y (sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m y v)) ∧
      (∀ ξ y v, (mapBundle 𝒜' h').ev hℓ m (e.φ y) (T ξ) (e.D y v) = g y ((mapBundle 𝒜 h).ev hℓ m y ξ v)) ∧
      glue hN (mapOr 𝒜 h hℓ (hU'.pull hc 𝒜 hl ha hu h h') hn hn') = mapOr 𝒜' h' hℓ hU' hm hm' := by
  obtain ⟨S, T, hN, h1, h2, -, h3⟩ := exists_mapOr_iso (𝒜 := 𝒜) hc hl ha hu h (h' := h') hℓ hU' hn hn' e₁ hm hm'
  obtain ⟨g, S', T', hN', k0, k1, k2, k3⟩ := exists_mapOr_embed 𝒜 𝒜' h' hℓ hU' hm hm'
  refine ⟨fun y => g (e.φ y), S.trans S', T.trans T', hN.trans hN', fun y hy r v => ?_, fun v y => ?_, fun ξ y v => ?_, ?_⟩
  · rw [hu y hy]; exact k0 _ r v
  · exact (k1 (S v) (e.φ y)).trans (congrArg _ (h1 v y))
  · exact (congrArg (fun L => L (e.D y v)) (k2 (T ξ) (e.φ y))).trans (congrArg (g (e.φ y)) (h2 ξ y v))
  · rw [← glue_glue hN hN', h3, k3]

end Iso

end Orientation

end SFT
