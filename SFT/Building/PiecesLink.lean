import SFT.Building.PiecesNearWalkFix
import SFT.Building.PiecesEmbedding
import Mathlib.Analysis.Complex.Conformal

/-!
# The ends of the pieces of a glued surface, continued through trivial cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3 and 8.

Let `S_r` be the surface glued from the domain `S` of a building with parameters `r`.  The end at a puncture `x` of `S`, continued through the glued necks and the cylinders of a chain (`walkPt`), is a holomorphic map of a strip to `S_r`.
If a part of `S_r` is a second glued surface `S'_{r'}`, by a holomorphic embedding `Φ` which is the inclusion near one circle of the disc at `x`, then `Φ` maps the end of `S'_{r'}` at `x` to this continued end, by the identity theorem.

* `NodedSurface.eqOn_of_holStrip`: the identity theorem for holomorphic strips in a surface;
* `FamConv.WalkHol`, `walkHol_walk`: `(s, t) ↦ [walkPt (s, t)]` is holomorphic, up to the total length of the chain if all necks are glued;
* **`FamConv.link_neck`, `FamConv.link_end`**: the comparison of the necks and of the ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

/-! ## 1. The identity theorem -/

namespace NodedSurface

variable {X : NodedSurface}

/-- A holomorphic strip in a holomorphic coordinate, as a function of `s + it`. -/
theorem differentiableAt_of_holStrip {κ : ℝ × ℝ → X.S} {p : ℝ × ℝ} (h : HolStrip X.j κ p) {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) (hp : κ p ∈ φ.source) :
    DifferentiableAt ℂ (fun z : ℂ => φ (κ (z.re, z.im))) (p.1 + p.2 * Complex.I) := by
  have e0 : ((p.1 + p.2 * Complex.I : ℂ).re, (p.1 + p.2 * Complex.I : ℂ).im) = p := by simp
  obtain ⟨h1, h2⟩ := hφ.2.2 _ hp
  have h3 := h.1.mdifferentiableAt (by simp)
  have h4 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (fun q => φ (κ q)) p := h1.comp p h3
  have h5 : HasFDerivAt (fun q => φ (κ q)) (fderiv ℝ (fun q => φ (κ q)) p) p := (mdifferentiableAt_iff_differentiableAt.1 h4).hasFDerivAt
  have h6 : ∀ v : ℝ × ℝ, fderiv ℝ (fun q => φ (κ q)) p v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (κ p) : E2 →L[ℝ] ℂ) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ p : ℝ × ℝ →L[ℝ] E2) v) := fun v => by
    have h7 := mfderiv_comp p h1 h3
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℂ => T v) h7
  let e : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  have h8 : HasFDerivAt (fun z : ℂ => φ (κ (z.re, z.im))) ((fderiv ℝ (fun q => φ (κ q)) p).comp e) (p.1 + p.2 * Complex.I) :=
    HasFDerivAt.comp (g := fun q : ℝ × ℝ => φ (κ q)) (p.1 + p.2 * Complex.I : ℂ) (by change HasFDerivAt _ _ ((p.1 + p.2 * Complex.I : ℂ).re, (p.1 + p.2 * Complex.I : ℂ).im); rw [e0]; exact h5) e.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h8.differentiableAt, ?_⟩
  rw [h8.fderiv]
  have e1 : e Complex.I = (0, 1) := by simp [e]
  have e2 : e 1 = (1, 0) := by simp [e]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e1, e2, h6, h6, h.2]
  exact h2 _

/-- **The identity theorem for holomorphic strips**: two strips which agree near one point of a connected open set `D ⊆ ℝ²`, and are holomorphic on `D`, agree on `D`. -/
theorem eqOn_of_holStrip {f g : ℝ × ℝ → X.S} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hc : IsPreconnected D) (hf : ∀ p ∈ D, HolStrip X.j f p) (hg : ∀ p ∈ D, HolStrip X.j g p) {p₀ : ℝ × ℝ} (h₀ : p₀ ∈ D) (h : f =ᶠ[𝓝 p₀] g) : EqOn f g D := by
  let A : Set (ℝ × ℝ) := {p | f =ᶠ[𝓝 p] g}
  have hA : IsOpen A := isOpen_setOf_eventually_nhds
  have key : closure A ∩ D ⊆ A := by
    rintro p ⟨hp, hpD⟩
    by_contra hpA
    have hcf := (hf p hpD).1.continuousAt
    have hcg := (hg p hpD).1.continuousAt
    have hfr : ∃ᶠ q in 𝓝 p, f =ᶠ[𝓝 q] g := mem_closure_iff_frequently.1 hp
    have e : f p = g p := tendsto_nhds_unique_of_frequently_eq hcf hcg (hfr.mono fun q hq => hq.self_of_nhds)
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart (f p)
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ D ∧ f q ∈ φ.source ∧ g q ∈ φ.source :=
      Filter.Eventually.and (hD.mem_nhds hpD) ((hcf.eventually (φ.open_source.mem_nhds hφ.1)).and (hcg.eventually (φ.open_source.mem_nhds (e ▸ hφ.1))))
    let c : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
    let z₀ : ℂ := p.1 + p.2 * Complex.I
    have hcz : c z₀ = p := by simp [c, z₀]
    have hcc : Continuous c := Complex.continuous_re.prodMk Complex.continuous_im
    have hback : ∀ z : ℂ, ((c z).1 + (c z).2 * Complex.I : ℂ) = z := fun z => Complex.re_add_im z
    have h2 : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun z => φ (f (c z))) z ∧ DifferentiableAt ℂ (fun z => φ (g (c z))) z := by
      have := (hcc.continuousAt (x := z₀)).eventually (by rw [hcz]; exact h1)
      filter_upwards [this] with z ⟨k1, k2, k3⟩
      have a1 := differentiableAt_of_holStrip (hf _ k1) hφ k2
      have a2 := differentiableAt_of_holStrip (hg _ k1) hφ k3
      rw [hback] at a1 a2
      exact ⟨a1, a2⟩
    have h3 : AnalyticAt ℂ (fun z => φ (f (c z))) z₀ := Complex.analyticAt_iff_eventually_differentiableAt.2 (h2.mono fun _ h => h.1)
    have h4 : AnalyticAt ℂ (fun z => φ (g (c z))) z₀ := Complex.analyticAt_iff_eventually_differentiableAt.2 (h2.mono fun _ h => h.2)
    let b : ℝ × ℝ → ℂ := fun q => q.1 + q.2 * Complex.I
    have hbc : Continuous b := by fun_prop
    have hcb : ∀ q, c (b q) = q := fun q => by simp [b, c]
    have h5 : ∃ᶠ z in 𝓝[≠] z₀, φ (f (c z)) = φ (g (c z)) := by
      refine fun hh => mem_closure_iff_frequently.1 hp ?_
      filter_upwards [(hbc.continuousAt (x := p)).eventually (eventually_nhdsWithin_iff.1 hh)] with q hq hqA
      refine hq (fun h => hpA ?_) (by rw [hcb]; exact congrArg φ (show f q = g q from hqA.self_of_nhds))
      have k1 : q = p := by rw [← hcb q, ← hcz]; exact congrArg c h
      exact k1 ▸ hqA
    have h6 := h3.frequently_eq_iff_eventually_eq h4 |>.1 h5
    refine hpA ?_
    have h7 := (hbc.continuousAt (x := p)).eventually h6
    filter_upwards [h7, h1] with q k1 k2
    rw [hcb] at k1
    exact φ.injOn k2.2.1 k2.2.2 k1
  have h1 : D ⊆ A := hc.subset_of_closure_inter_subset hA ⟨p₀, h₀, h⟩ key
  exact fun p hp => (h1 hp).self_of_nhds

end NodedSurface

/-! ## 2. Strips -/

section Strip

variable {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] {k : AlmostComplexStructure E2 M} {κ κ' : ℝ × ℝ → M} {p : ℝ × ℝ}

lemma HolStrip.congr (h : HolStrip k κ p) (e : κ' =ᶠ[𝓝 p] κ) : HolStrip k κ' p := by
  refine ⟨h.1.congr_of_eventuallyEq e, ?_⟩
  rw [e.mfderiv_eq, e.self_of_nhds]; exact h.2

lemma HolStrip.affine {r : ℝ} {c : ℝ × ℝ} (h : HolStrip k κ (r • p + c)) : HolStrip k (fun q => κ (r • q + c)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => r • q + c) (r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := ((hasFDerivAt_id p).const_smul r).add_const c
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ => r • q + c) p := (contDiff_id.const_smul r |>.add contDiff_const).contMDiff.contMDiffAt
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (fun q => κ (r • q + c)) p = _ := mfderiv_comp p (h.1.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have h3 : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (fun q => κ (r • q + c)) p : ℝ × ℝ →L[ℝ] E2) v = r • (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ (r • p + c) : ℝ × ℝ →L[ℝ] E2) v := fun v => by
    rw [h2]
    have h4 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => r • q + c) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) v = r • v := by rw [mfderiv_eq_fderiv, h1.fderiv]; rfl
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ (r • p + c) : ℝ × ℝ →L[ℝ] E2) h4).trans (map_smul _ _ _)
  refine ⟨h.1.comp p hs, (h3 _).trans ?_⟩
  exact ((congrArg (r • ·) h.2).trans (map_smul (k.J (κ (r • p + c)) : E2 →L[ℝ] E2) _ _).symm).trans (congrArg (k.J (κ (r • p + c))) (h3 _)).symm

lemma HolStrip.translate {c : ℝ × ℝ} (h : HolStrip k κ (p - c)) : HolStrip k (fun q => κ (q - c)) p := by
  have h1 : HolStrip k κ ((1 : ℝ) • p + -c) := by rwa [one_smul, ← sub_eq_add_neg]
  exact h1.affine.congr (.of_forall fun q => by simp only [one_smul, ← sub_eq_add_neg])

lemma HolStrip.reflect {c : ℝ × ℝ} (h : HolStrip k κ (c - p)) : HolStrip k (fun q => κ (c - q)) p := by
  have h1 : HolStrip k κ ((-1 : ℝ) • p + c) := by rwa [neg_one_smul, neg_add_eq_sub]
  exact h1.affine.congr (.of_forall fun q => by simp only [neg_one_smul, neg_add_eq_sub])

end Strip

/-! ## 3. The continued ends are holomorphic -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {P₀ F₀ : Set (NodedSurface.sigma Y).S}

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {P : orbits H} {γ : EmbeddedLoop E Q}

/-- The domain of `q_i`. -/
abbrev srf (C : FamConv 𝓕 L β v₀ l αs) (i : ι) : NodedSurface := MultiDisks.glued 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) (𝓕.agrees_parO (C.pp i))

/-- The conditions on the domain of `q_i` which are used below. -/
structure GoodDom (C : FamConv 𝓕 L β v₀ l αs) (T : Set (NodedSurface.sigma Y).S) (i : ι) : Prop where
  dom : (C.pp i).1 ∈ glueDom hB
  len : ∀ j, pairGl (C.pp i).1 j ≠ 0 → 2 < glLength (pairGl (C.pp i).1 j)
  fix : ∀ c y, (⟨c, y⟩ : (NodedSurface.sigma Y).S) ∈ T → ((𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).J y = (Y c).j.J y
  nonneg : ∀ z, 0 ≤ C.rr z i

theorem eventually_goodDom (C : FamConv 𝓕 L β v₀ l αs) {T : Set (NodedSurface.sigma Y).S} (hs : C.StrFix T) : ∀ᶠ i in l, C.GoodDom T i := by
  filter_upwards [C.eventually_dom, C.eventually_pairGl 2, hs, C.rr_nonneg] with i h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

variable {C : FamConv 𝓕 L β v₀ l αs} {T : Set (NodedSurface.sigma Y).S} {i : ι}

lemma GoodDom.pos_iff (G : C.GoodDom T i) (z : IfacePair B) : 0 < C.rr z i ↔ pairGl (C.pp i).1 (.inl z) ≠ 0 :=
  ⟨fun h => (pairGl_iface_ne G.dom).2 h.ne', fun h => (G.nonneg z).lt_of_ne' ((pairGl_iface_ne G.dom).1 h)⟩

/-- The projection along a holomorphic strip in `S`. -/
lemma GoodDom.strip (G : C.GoodDom T i) {κ : ℝ × ℝ → (NodedSurface.sigma Y).S} {p : ℝ × ℝ} (h : HolStrip (NodedSurface.sigma Y).j κ p) (h1 : κ p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1))
    (h5 : κ p ∈ T ∨ (∃ j b, κ p ∈ 𝓕.𝔅.disc (pairPt (B := B) (j, b))) ∨ ∃ z ∈ B.neg ∪ B.pos, κ p ∈ (𝓕.𝔅.chart z).symm '' closedBall 0 1) : HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) (κ q)) p := by
  have hk : (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).j.J (κ p) = (NodedSurface.sigma Y).j.J (κ p) := by
    rcases h5 with h5 | ⟨j, b, h5⟩ | ⟨z, hz, h5⟩
    · exact G.fix _ _ h5
    · obtain ⟨c, y, e1, -, -⟩ := pair_piece G.dom j b
      rw [e1, disc_eq (hB := hB)] at h5
      obtain ⟨q, hq, e⟩ := h5
      rw [← e]
      exact 𝓕.agrees_parO (C.pp i) c y q hq
    · rw [chart_free hz] at h5
      exact 𝓕.free_agrees z hz _ _ h5 _ ((𝓕.T.F _).v_mem (𝓕.parO (C.pp i) _))
  have h6 : HolStrip (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).j κ p := h.change hk
  exact HolStrip.comp (M := (MultiDisks.withK fun c => (𝓕.S.G c).𝔡.j (𝓕.parO (C.pp i) c).1.2).S) (M' := (C.srf i).S) (f := 𝓕.prP (C.pp i)) h6 (MultiDisks.contMDiffAt_proj (𝓕.agrees_parO (C.pp i)) h1) fun v => MultiDisks.D_J (𝓕.agrees_parO (C.pp i)) h1 v

/-- The disc at a point of an interface pair lies in the domain of the projection, up to the length of the neck. -/
lemma GoodDom.polar_mem (G : C.GoodDom T i) (z : IfacePair B) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : 0 < C.rr z i → p.1 < C.len z i) :
    (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := by
  by_cases h0 : pairGl (C.pp i).1 (.inl z) = 0
  · refine MultiDisks.core_subset_dom ((offGlued_iff G.dom).1 fun j hj b' h => ?_)
    by_cases e : ((.inl z : IfacePair B ⊕ FloorNode B), b) = (j, b')
    · exact hj ((Prod.mk_inj.1 e).1 ▸ h0)
    · exact Set.disjoint_left.1 (disc_disjoint 𝓕.𝔅 hB e) (polar_mem_disc _ hp) h
  · exact polar_mem_dom G.dom h0 hp (hp' ((G.pos_iff z).2 h0))

lemma GoodDom.disc (G : C.GoodDom T i) (z : IfacePair B) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : 0 < C.rr z i → p.1 < C.len z i) :
    HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) q)) p := by
  have hh := 𝓕.𝔅.isHolChart (pairPt_mem (B := B) (.inl z, b))
  exact G.strip (holStrip_polar hh.1 (hh.2 (expPolar_mem_ball hp))) (G.polar_mem z b hp hp') (.inr (.inl ⟨.inl z, b, polar_mem_disc _ hp⟩))

/-- The disc at a free puncture lies in the domain of the projection. -/
lemma GoodDom.free_mem (G : C.GoodDom T i) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.neg ∪ B.pos) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart y) p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := by
  have hm : y ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := .inl (hy.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))
  have hn : y ∉ (NodedSurface.sigma Y).nodalPts := fun h => Set.disjoint_left.1 hB.free_nodal (hy.elim (fun h => .inl (.inl h)) .inr) h
  exact MultiDisks.core_subset_dom ((offGlued_iff G.dom).1 fun j _ b h =>
    Set.disjoint_left.1 (𝓕.𝔅.disjoint_disc hm (pairPt_mem _) fun e => hn (e ▸ ⟨_, pairPt_nodes' j b, Sym2.mem_mk_left _ _⟩)) (polar_mem_disc _ hp) h)

/-- The cylinder of a step lies in the domain of the projection, from its lower to its upper disc. -/
lemma GoodDom.cyl (G : C.GoodDom T i) {d : Bool} {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (hT : CylOn B T σ) {q : ℝ × ℝ} (h0 : 0 ≤ q.1 ∨ C.rr σ.z i = 0) (h1 : q.1 ≤ σ.e.1) : HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) (σ.K q)) q := by
  rcases lt_or_ge q.1 0 with h2 | h2
  · have h3 := h0.resolve_left (not_le.2 h2)
    have h4 := G.disc σ.z d (p := 0 - q) (by change 0 ≤ 0 - q.1; linarith) (fun h => absurd h3 h.ne')
    refine h4.reflect.congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h2)] with r hr
    rw [pairPt_dst, h.discs.low _ (by change 0 ≤ 0 - r.1; linarith), zero_sub, neg_neg]
  · have h3 := h.discs.core q (by linarith) (by linarith)
    refine G.strip (hT q).2 (coreSet_subset_dom G.dom (T := ∅) zero_le_two (fun j hj => G.len j hj) ⟨notMem_empty _, fun x hx hx' => h3 ?_⟩) (.inl (hT q).1)
    exact mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, image_mono ball_subset_closedBall hx'⟩

/-- The two readings of a glued neck, in the direction `d`. -/
lemma GoodDom.pr_same (G : C.GoodDom T i) (d : Bool) (z : IfacePair B) (h : 0 < C.rr z i) {p : ℝ × ℝ} (hp : 0 < p.1) (hp' : p.1 < C.len z i) :
    𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z)) p) = 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (dst d z)) ((C.len z i, C.twi z i) - p)) := by
  have h1 := proj_polar_eq (𝔅 := 𝓕.𝔅) (𝓕.agrees_parO (C.pp i)) G.dom (j := .inl z) (b := !d) ((G.pos_iff z).1 h) hp hp'
  rw [Bool.not_not, pairPt_src, pairPt_dst] at h1
  exact h1.symm

/-- **The continued end at `y` is holomorphic**, up to the depth `|w| + R` if `D` holds. -/
def WalkHol (C : FamConv 𝓕 L β v₀ l αs) (w : List (Step B)) (y : (NodedSurface.sigma Y).S) (D : ι → Prop) (R : ι → ℝ) : Prop :=
  ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 < p.1 → (C.Unbroken i w → D i → p.1 < (C.tot i w).1 + R i) → HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) (C.walkPt i w y q)) p

/-- The cylinder of a step and the chain behind it. -/
theorem WalkHol.behind (hG : ∀ᶠ i in l, C.GoodDom T i) {d : Bool} {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) (hT : CylOn B T σ) {w : List (Step B)} {D : ι → Prop} {R : ι → ℝ} (hw : WalkHol C w σ.p D R) :
    ∀ᶠ i in l, ∀ q : ℝ × ℝ, (0 ≤ q.1 ∨ C.rr σ.z i = 0) → (C.Unbroken i w → D i → q.1 < σ.e.1 + (C.tot i w).1 + R i) → HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) (FamConv.behind σ (C.walkPt i w σ.p) q)) q := by
  filter_upwards [hG, hw, C.behind_start h w 1] with i G h1 h2 q hq hq'
  rcases le_or_gt q.1 σ.e.1 with h3 | h3
  · refine (G.cyl h hT hq h3).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds (show q.1 < σ.e.1 + 1 by linarith))] with r hr
    rw [h2 r (le_of_lt hr)]
  · refine (h1 (q - σ.e) (by change 0 < q.1 - σ.e.1; linarith) (fun k1 k2 => ?_)).translate.congr ?_
    · have := hq' k1 k2
      change q.1 - σ.e.1 < _; linarith
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h3)] with r hr
      rw [behind_of_ge (le_of_lt hr)]

/-- The points of a chain behind its first neck. -/
theorem pr_behind {d : Bool} {σ : Step B} (G : C.GoodDom T i) (h : IsCylStep 𝓕.𝔅 L v₀ d P γ σ) {w : List (Step B)} (h0 : 0 < C.rr σ.z i) {p : ℝ × ℝ} (hp : 0 < p.1) :
    𝓕.prP (C.pp i) (C.walkPt i (σ :: w) (src d σ.z) p) = 𝓕.prP (C.pp i) (FamConv.behind σ (C.walkPt i w σ.p) (p - (C.len σ.z i, C.twi σ.z i))) := by
  rcases lt_or_ge p.1 (C.len σ.z i) with h2 | h2
  · rw [C.walkPt_disc fun _ => h2, G.pr_same d σ.z h0 hp h2, h.discs.low _ (by change 0 ≤ C.len σ.z i - p.1; linarith), behind_of_lt (by change p.1 - C.len σ.z i < σ.e.1; linarith [h.discs.nonneg]), neg_sub]
  · rw [C.walkPt_behind h0 h2]

/-- **The continued ends are holomorphic.** -/
theorem walkHol_walk (hG : ∀ᶠ i in l, C.GoodDom T i) {d : Bool} {D : ι → Prop} {R : ι → ℝ} : ∀ (w : List (Step B)) {x y : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ d P γ x w y → (∀ σ ∈ w, CylOn B T σ) →
    WalkHol C [] y D R → WalkHol C w x D R
  | [], x, y, hw, _, hy => by obtain rfl : x = y := hw; exact hy
  | σ :: w, x, y, hw, hT, hy => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have hTσ := hT σ List.mem_cons_self
    have ih := walkHol_walk hG w hw (fun τ hτ => hT τ (List.mem_cons_of_mem _ hτ)) hy
    filter_upwards [hG, ih.behind hG hσ hTσ] with i G h1 p hp hp'
    by_cases h0 : 0 < C.rr σ.z i
    swap
    · refine (G.disc σ.z (!d) hp.le (fun h => absurd h h0)).congr (.of_forall fun q => by beta_reduce; rw [C.walkPt_disc fun h => absurd h h0, pairPt_src])
    rcases lt_or_ge p.1 (C.len σ.z i) with h5 | h5
    · refine (G.disc σ.z (!d) hp.le (fun _ => h5)).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h5)] with q hq
      rw [C.walkPt_disc fun _ => hq, pairPt_src]
    · have h8 := h1 (p - (C.len σ.z i, C.twi σ.z i)) (.inl (by change 0 ≤ p.1 - C.len σ.z i; linarith)) (fun k1 k2 => by
        have := hp' (List.forall_mem_cons.2 ⟨h0, k1⟩) k2
        change p.1 < C.len σ.z i + σ.e.1 + (C.tot i w).1 + R i at this
        change p.1 - C.len σ.z i < _; linarith)
      refine h8.translate.congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
      exact pr_behind G hσ h0 hq

/-- The last end: an interface pair. -/
theorem walkHol_iface (hG : ∀ᶠ i in l, C.GoodDom T i) (z : IfacePair B) (d : Bool) : WalkHol C [] (src d z) (fun i => 0 < C.rr z i) (C.len z) := by
  filter_upwards [hG] with i G p hp hp'
  refine (G.disc z (!d) hp.le (fun h => ?_)).congr (.of_forall fun q => by beta_reduce; rw [walkPt, pairPt_src])
  have := hp' (fun _ h => absurd h List.not_mem_nil) h
  simpa [tot] using this

/-- The last end: a free puncture on `T`. -/
theorem walkHol_free (hG : ∀ᶠ i in l, C.GoodDom T i) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.neg ∪ B.pos) (hT : OnT 𝓕.𝔅 T y) (R : ι → ℝ) : WalkHol C [] y (fun _ => False) R := by
  filter_upwards [hG] with i G p hp _
  have hh := 𝓕.𝔅.isHolChart (z := y) (.inl (hy.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h)))
  exact (G.strip (holStrip_polar hh.1 (hh.2 (expPolar_mem_ball hp.le))) (G.free_mem hy hp.le) (.inl (hT p hp.le))).congr (.of_forall fun q => by beta_reduce; rw [walkPt])

/-! ## 4. The end at the upper point -/

/-- **The two readings of a glued chain** are the same neck. -/
theorem pr_walk_same (hG : ∀ᶠ i in l, C.GoodDom T i) (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 →
    ∀ᶠ i in l, C.Unbroken' i z w → ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < (C.tot' i z w).1 → 𝓕.prP (C.pp i) (C.walkPt i w x p) = 𝓕.prP (C.pp i) (C.backPt i z w (C.tot' i z w - p))
  | [], x, hw => by
    obtain rfl : x = z.1.1 := hw
    filter_upwards [hG] with i G h0 p hp hp'
    have e : C.tot' i z [] = (C.len z i, C.twi z i) := by simp [tot', tot]
    rw [e] at hp' ⊢
    rw [walkPt, backPt]
    exact G.pr_same true z h0.2 hp hp'
  | σ :: w, x, hw => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    filter_upwards [pr_walk_same hG z w hw, hG, C.behind_start hσ w 0] with i h1 G h3 h0 p hp hp'
    obtain ⟨h4, h5⟩ := C.unbroken'_cons.1 h0
    rw [pr_behind G hσ h4 hp]
    set q : ℝ × ℝ := p - (C.len σ.z i, C.twi σ.z i) with hq
    rw [C.tot'_cons] at hp' ⊢
    change p.1 < C.len σ.z i + σ.e.1 + (C.tot' i z w).1 at hp'
    rcases le_or_gt q.1 σ.e.1 with h7 | h7
    · rw [h3 q (by linarith), C.backPt_of_ge h5]
      · congr 2
        exact Prod.ext (by simp only [hq, Prod.fst_sub, Prod.fst_add]; ring) (by simp only [hq, Prod.snd_sub, Prod.snd_add]; ring)
      · change (C.tot' i z w).1 ≤ C.len σ.z i + σ.e.1 + (C.tot' i z w).1 - p.1
        change p.1 - C.len σ.z i ≤ σ.e.1 at h7
        linarith
    · change σ.e.1 < p.1 - C.len σ.z i at h7
      rw [behind_of_ge h7.le, h1 h5 (q - σ.e) (by change 0 < p.1 - C.len σ.z i - σ.e.1; linarith) (by change p.1 - C.len σ.z i - σ.e.1 < _; linarith), C.backPt_of_lt fun _ => ?_]
      · congr 2
        exact Prod.ext (by simp only [hq, Prod.fst_sub, Prod.fst_add]; ring) (by simp only [hq, Prod.snd_sub, Prod.snd_add]; ring)
      · change C.len σ.z i + σ.e.1 + (C.tot' i z w).1 - p.1 < _
        linarith

/-- **The end at the upper point of `z`, continued downwards, is holomorphic**, up to the total length if all necks are glued. -/
theorem backHol (hG : ∀ᶠ i in l, C.GoodDom T i) (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 → (∀ σ ∈ w, CylOn B T σ) →
    ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 < p.1 → (C.Unbroken' i z w → p.1 < (C.tot' i z w).1) → HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) (C.backPt i z w q)) p
  | [], x, hw, _ => by
    filter_upwards [hG] with i G p hp hp'
    refine (G.disc z true hp.le (fun h => ?_)).congr (.of_forall fun q => by beta_reduce; rw [backPt]; rfl)
    have := hp' ⟨fun _ h => absurd h List.not_mem_nil, h⟩
    simpa [tot', tot] using this
  | σ :: w, x, hw, hT => by
    have hw0 := hw
    have hT0 := hT
    obtain ⟨rfl, hσ, hw⟩ := hw
    have hTσ := hT σ List.mem_cons_self
    have hTw := fun τ hτ => hT τ (List.mem_cons_of_mem _ hτ)
    filter_upwards [hG, backHol hG z w hw hTw, walkHol_walk hG w hw hTw (walkHol_iface hG z true), walkHol_walk hG (σ :: w) hw0 hT0 (walkHol_iface hG z true), pr_walk_same hG z w hw, pr_walk_same hG z (σ :: w) hw0, C.walkPt_start w σ.p 1,
      C.eventually_tot' z w hw 1 zero_le_one] with i G h1 h2 h2' h3 h3' h4 h5 p hp hp'
    by_cases h0 : C.Unbroken' i z (σ :: w)
    · -- all necks are glued
      have h8 := hp' h0
      refine (h2' (C.tot' i z (σ :: w) - p) (by change 0 < (C.tot' i z (σ :: w)).1 - p.1; linarith) (fun _ _ => ?_)).reflect.congr ?_
      · change (C.tot i (σ :: w)).1 + C.len z i - p.1 < _; linarith
      · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h8), continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq hq'
        rw [h3' h0 (C.tot' i z (σ :: w) - q) (by change 0 < (C.tot' i z (σ :: w)).1 - q.1; linarith) (by change (C.tot' i z (σ :: w)).1 - q.1 < _; linarith), sub_sub_cancel]
    by_cases hU : C.Unbroken' i z w
    swap
    · exact (h1 p hp (fun h => absurd h hU)).congr (.of_forall fun q => by beta_reduce; rw [C.backPt_of_lt fun h => absurd h hU])
    have hr : C.rr σ.z i = 0 := ((G.nonneg σ.z).eq_or_lt.resolve_right fun h => h0 (C.unbroken'_cons.2 ⟨h, hU⟩)).symm
    have h7 := h5 hU
    rcases lt_or_ge p.1 (C.tot' i z w).1 with h8 | h8
    · refine (h1 p hp fun _ => h8).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h8)] with q hq
      rw [C.backPt_of_lt fun _ => hq]
    · refine (G.cyl hσ hTσ (q := σ.e + C.tot' i z w - p) (.inr hr) (by change σ.e.1 + (C.tot' i z w).1 - p.1 ≤ _; linarith)).reflect.congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (show (C.tot' i z w).1 - 1 < p.1 by linarith))] with q hq
      rcases lt_or_ge q.1 (C.tot' i z w).1 with h9 | h9
      · have k1 : 0 < (C.tot' i z w - q).1 := by change 0 < (C.tot' i z w).1 - q.1; linarith
        have k2 := h3 hU (C.tot' i z w - q) k1 (by change (C.tot' i z w).1 - q.1 < _; linarith)
        rw [sub_sub_cancel] at k2
        rw [C.backPt_of_lt fun _ => h9, ← k2, h4 _ (by change (C.tot' i z w).1 - q.1 ≤ 1; linarith), hσ.discs.up _ k1.le]
        congr 2; abel
      · rw [C.backPt_of_ge hU h9]

/-- A chain which goes up ends on a floor which is not below its first floor. -/
theorem _root_.SFT.IsWalk.floor_le {𝔅 : BuildingDisks B} : ∀ {w : List (Step B)} {x y : (NodedSurface.sigma Y).S}, IsWalk 𝔅 L v₀ true P γ x w y → B.floor x ≤ B.floor y
  | [], x, y, hw => by obtain rfl : x = y := hw; exact le_rfl
  | σ :: w, x, y, hw => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    have h1 := hw.floor_le
    have h2 : B.floor σ.p = B.floor σ.z.1.2 := congrArg Fin.val (flo_end hσ.mem hσ.discs)
    have h3 := σ.z.2.2
    change B.floor σ.z.1.1 ≤ _
    omega

/-- The points of the cylinder of a step between the discs lie in the domain of the projection. -/
lemma GoodDom.cyl_mem (G : C.GoodDom T i) {σ : Step B} (h : IsCylStep 𝓕.𝔅 L v₀ true P γ σ) {q : ℝ × ℝ} (h0 : 0 < C.rr σ.z i → -C.len σ.z i < q.1) (h1 : q.1 ≤ σ.e.1) : σ.K q ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) := by
  rcases lt_or_ge q.1 0 with h2 | h2
  · have h4 := G.polar_mem σ.z true (p := -q) (by change 0 ≤ -q.1; linarith) (fun h => by have := h0 h; change -q.1 < _; linarith)
    rwa [pairPt_dst, h.discs.low _ (by change 0 ≤ -q.1; linarith), neg_neg] at h4
  · have h3 := h.discs.core q (by linarith) (by linarith)
    refine coreSet_subset_dom G.dom (T := ∅) zero_le_two (fun j hj => G.len j hj) ⟨notMem_empty _, fun x hx hx' => h3 ?_⟩
    exact mem_iUnion₂.2 ⟨x, (endSystem δ hB).finite_pts.mem_toFinset.2 hx, image_mono ball_subset_closedBall hx'⟩

/-- **The points of a glued chain, read from the upper point `y` of `z`**: they lie in the disc at `y` up to the length of the neck at `z`, and on lower floors behind it. -/
theorem backPt_cases (hG : ∀ᶠ i in l, C.GoodDom T i) (z : IfacePair B) : ∀ (w : List (Step B)) {x : (NodedSurface.sigma Y).S}, IsWalk 𝓕.𝔅 L v₀ true P γ x w z.1.1 → ∀ᶠ i in l, C.Unbroken' i z w → ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < (C.tot' i z w).1 →
    (C.backPt i z w p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p ∧ p.1 < C.len z i) ∨ (C.backPt i z w p ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) ∧ B.floor (C.backPt i z w p) < B.floor z.1.2)
  | [], x, hw => .of_forall fun i h0 p hp hp' => .inl ⟨by rw [backPt], by simpa [tot', tot] using hp'⟩
  | σ :: w, x, hw => by
    obtain ⟨rfl, hσ, hw⟩ := hw
    filter_upwards [backPt_cases hG z w hw, hG] with i h1 G h0 p hp hp'
    obtain ⟨h4, h5⟩ := C.unbroken'_cons.1 h0
    rcases lt_or_ge p.1 (C.tot' i z w).1 with h6 | h6
    · rw [C.backPt_of_lt fun _ => h6]; exact h1 h5 p hp h6
    · refine .inr ?_
      rw [C.backPt_of_ge h5 h6]
      rw [C.tot'_cons] at hp'
      change p.1 < C.len σ.z i + σ.e.1 + (C.tot' i z w).1 at hp'
      refine ⟨G.cyl_mem hσ (fun _ => by change _ < σ.e.1 + (C.tot' i z w).1 - p.1; linarith) (by change σ.e.1 + (C.tot' i z w).1 - p.1 ≤ _; linarith), ?_⟩
      have k1 : B.floor (σ.K (σ.e + C.tot' i z w - p)) = B.floor σ.z.1.2 := congrArg Fin.val (hσ.discs.floor _)
      have k2 : B.floor σ.p = B.floor σ.z.1.2 := congrArg Fin.val (flo_end hσ.mem hσ.discs)
      have k3 := hw.floor_le
      have k4 := z.2.2
      omega

/-- The point of depth `0` in the disc at a point of an interface pair has no other representative. -/
lemma GoodDom.eq_of_zero (G : C.GoodDom T i) (z : IfacePair B) (b : Bool) {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1)) {p : ℝ × ℝ} (hp : p.1 = 0)
    (e : 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) p) = 𝓕.prP (C.pp i) y) : (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) p = y := by
  have h1 := G.polar_mem z b (p := p) hp.ge fun h => by
    have := G.len _ ((G.pos_iff z).1 h)
    change 2 < C.len z i at this; linarith
  refine ((MultiDisks.proj_eq_iff (𝓕.agrees_parO (C.pp i)) h1 hy).1 e).resolve_right fun h => ?_
  obtain ⟨j, b', r, -, hr, -, e1, -⟩ := exists_polar_of_rel G.dom h
  have := (polar_inj_pair (hB := hB) hp.ge hr.le e1).2
  linarith

/-- Two points of one disc with the same image are equal. -/
lemma GoodDom.eq_of_disc (G : C.GoodDom T i) (z : IfacePair B) (b : Bool) {p q : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : 0 < C.rr z i → p.1 < C.len z i) (hq : 0 ≤ q.1) (hq' : 0 < C.rr z i → q.1 < C.len z i)
    (e : 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) p) = 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) q)) :
    (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) p = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, b))) q := by
  refine ((MultiDisks.proj_eq_iff (𝓕.agrees_parO (C.pp i)) (G.polar_mem z b hp hp') (G.polar_mem z b hq hq')).1 e).resolve_right fun h => ?_
  obtain ⟨j, b', r, -, hr, hr', e1, e2⟩ := exists_polar_of_rel G.dom h
  have h1 := (polar_inj_pair (hB := hB) hp hr.le e1).1
  have h2 := (polar_inj_pair (hB := hB) (p' := (glLength (pairGl (C.pp i).1 j) - r.1, glTwist (pairGl (C.pp i).1 j) - r.2)) hq (by simp only; linarith) e2).1
  rw [h1] at h2
  have := (Prod.mk_inj.1 h2).2
  simp at this

/-- Equal points of a disc: the depths are equal, and the angles up to an integer. -/
lemma eq_add_int_of_polar_eq {𝔅 : BuildingDisks B} {x : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {p q : ℝ × ℝ} (hp : 0 ≤ p.1) (hq : 0 ≤ q.1) (e : (NodedSurface.sigma Y).polar (𝔅.chart x) p = (NodedSurface.sigma Y).polar (𝔅.chart x) q) :
    ∃ n : ℤ, p = (q.1, q.2 + n) :=
  eq_add_int_of_expPolar_eq ((𝔅.chart x).symm.injOn ((𝔅.isHolChart hx).2 (expPolar_mem_ball hp)) ((𝔅.isHolChart hx).2 (expPolar_mem_ball hq)) e)

end FamConv

/-! ## 5. Two glued surfaces -/

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}
  {P : orbits H} {γ : EmbeddedLoop E Q}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {P₀' F₀' : Set (NodedSurface.sigma Y').S}
  {𝓕' : BuildingFamily B' P₀' F₀'} {L' : BaseLoops B' N} {β' : ℝ → ℝ} {v₀' : (ZSp δ hB' N) 0} {ys : ι → Building H 3 (δ.δ 0).δ}
  {C : FamConv 𝓕 L β v₀ l αs} {C' : FamConv 𝓕' L' β' v₀' l ys} {T : Set (NodedSurface.sigma Y).S} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

/-- **The surface `S'_{r'}` lies in `S_r`** by the embedding `Φ`, which is the inclusion `ε` of `S'` in `S` at the points off the necks. -/
structure IsLink (C : FamConv 𝓕 L β v₀ l αs) (C' : FamConv 𝓕' L' β' v₀' l ys) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (i : ι) (Φ : (C'.srf i).S → (C.srf i).S) : Prop where
  emb : NodedSurface.IsEmb (X := C.srf i) (Y := C'.srf i) Φ
  proj : ∀ y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (C'.pp i).1), ε y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1) → Φ (𝓕'.prP (C'.pp i) y) = 𝓕.prP (C.pp i) (ε y)

/-- **The comparison of two ends.** `κ'` and `κ` are holomorphic half-cylinders or cylinders of length `R'`, `R` in the two surfaces, and `Φ ∘ κ' = κ` for small `s`; then this holds for all `s` for which both are defined. -/
theorem IsLink.eqOn {i : ι} {Φ : (C'.srf i).S → (C.srf i).S} (h : IsLink C C' ε i Φ) {κ' : ℝ × ℝ → (C'.srf i).S} {κ : ℝ × ℝ → (C.srf i).S} {D D' : Prop} {R R' : ℝ} (hR : D → 1 < R) (hR' : D' → 1 < R')
    (h1 : ∀ p : ℝ × ℝ, 0 < p.1 → (D' → p.1 < R') → HolStrip (C'.srf i).j κ' p) (h2 : ∀ p : ℝ × ℝ, 0 < p.1 → (D → p.1 < R) → HolStrip (C.srf i).j κ p) (h0 : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < 1 → Φ (κ' p) = κ p) :
    ∀ p : ℝ × ℝ, 0 < p.1 → (D' → p.1 < R') → (D → p.1 < R) → Φ (κ' p) = κ p := by
  let A : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ (D' → p.1 < R') ∧ (D → p.1 < R)}
  have hA : IsOpen A := by
    have a1 : ∀ (D : Prop) (R : ℝ), IsOpen {p : ℝ × ℝ | D → p.1 < R} := fun D R => by
      by_cases hD : D
      · simpa [hD] using isOpen_lt continuous_fst continuous_const
      · simp [hD]
    exact (isOpen_lt continuous_const continuous_fst).inter ((a1 D' R').inter (a1 D R))
  have hc : Convex ℝ A := by
    have a1 : ∀ (D : Prop) (R : ℝ), Convex ℝ {p : ℝ × ℝ | D → p.1 < R} := fun D R => by
      by_cases hD : D
      · simpa [hD] using convex_halfSpace_lt (𝕜 := ℝ) (f := fun p : ℝ × ℝ => p.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ R
      · simpa [hD] using convex_univ
    exact (convex_halfSpace_gt (𝕜 := ℝ) (f := fun p : ℝ × ℝ => p.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter ((a1 D' R').inter (a1 D R))
  have hp₀ : ((1 / 2 : ℝ), (0 : ℝ)) ∈ A := ⟨by norm_num, fun h => by have := hR' h; change (1 / 2 : ℝ) < _; linarith, fun h => by have := hR h; change (1 / 2 : ℝ) < _; linarith⟩
  have key := NodedSurface.eqOn_of_holStrip (X := C.srf i) (f := fun p => Φ (κ' p)) (g := κ) hA hc.isPreconnected
    (fun p hp => HolStrip.comp (M := (C'.srf i).S) (M' := (C.srf i).S) (h1 p hp.1 hp.2.1) h.emb.smooth.contMDiffAt fun v => h.emb.holo _ v) (fun p hp => h2 p hp.1 hp.2.2) hp₀ (by
      filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))] with q hq using h0 q hq.1 hq.2)
  exact fun p a1 a2 a3 => key ⟨a1, a2, a3⟩

theorem strFix_empty (C : FamConv 𝓕 L β v₀ l αs) : C.StrFix ∅ := .of_forall fun _ _ _ h => h.elim

/-- **A free end of `S'_{r'}`, continued through a chain** which ends at a free puncture or at an interface which is not glued. -/
theorem link_end (hs : C.StrFix T) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) {x' : (NodedSurface.sigma Y').S} (hx' : x' ∈ B'.neg ∪ B'.pos) {d : Bool} {z₀ : IfacePair B} (hx : ε x' = src d z₀) {w : List (Step B)} {y : (NodedSurface.sigma Y).S}
    (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y) (hT : ∀ σ ∈ w, CylOn B T σ) (hst : C.IsStop d w y) :
    ∀ᶠ i in l, ∀ Φ, IsLink C C' ε i Φ → ∀ p : ℝ × ℝ, 0 ≤ p.1 → Φ (𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart x') p)) = 𝓕.prP (C.pp i) (C.walkPt i w (src d z₀) p) := by
  have hG := C.eventually_goodDom hs
  have hG' := C'.eventually_goodDom C'.strFix_empty
  have hm : x' ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts := .inl (hx'.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))
  have hh := 𝓕'.𝔅.isHolChart hm
  have h1 : ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 < p.1 → HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) (C.walkPt i w (src d z₀) q)) p := by
    have key : ∀ {D : ι → Prop} {R : ι → ℝ}, WalkHol C [] y D R → (∀ᶠ i in l, C.Unbroken i w → ¬ D i) → ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 < p.1 → HolStrip (C.srf i).j (fun q => 𝓕.prP (C.pp i) (C.walkPt i w (src d z₀) q)) p := fun {D R} h1 h2 => by
      filter_upwards [walkHol_walk hG w hw hT h1, h2] with i h3 h4 p hp using h3 p hp fun k1 k2 => absurd k2 (h4 k1)
    cases hst with
    | free hy hd =>
      refine key (walkHol_free hG hy ?_ (fun _ => 0)) (.of_forall fun _ _ h => h)
      cases w with
      | nil =>
        obtain rfl : src d z₀ = y := hw
        exact absurd (show src d z₀ ∈ (NodedSurface.sigma Y).nodalPts by rw [← pairPt_src]; exact ⟨_, pairPt_nodes' (.inl z₀) _, Sym2.mem_mk_left _ _⟩)
          (Set.disjoint_left.1 hB.free_nodal (hy.elim (fun h => .inl (.inl h)) .inr))
      | cons σ w =>
        obtain ⟨τ, hτ, e, hm⟩ := hw.exists_last_mem
        rw [← e]; exact hτ.onT (hT τ hm)
    | broken z hy hz => subst hy; exact key (walkHol_iface hG z d) (hz.mono fun i h1 h2 h3 => h3.ne' (h1 h2))
  filter_upwards [hG, hG', h1, C.walkPt_start w (src d z₀) 1] with i G G' h2 h3 Φ hΦ p hp
  have h0 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < 1 → Φ (𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart x') p)) = 𝓕.prP (C.pp i) (C.walkPt i w (src d z₀) p) := fun p hp hp' => by
    have e : ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart x') p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z₀)) p := by rw [← hx]; exact hD x' hm _ (expPolar_mem_ball hp)
    rw [h3 p hp'.le, hΦ.proj _ (G'.free_mem hx' hp), e]
    rw [e, ← pairPt_src]
    exact G.polar_mem z₀ _ hp fun h => by have := G.len _ ((G.pos_iff z₀).1 h); change 2 < C.len z₀ i at this; linarith
  rcases hp.eq_or_lt with hp0 | hp0
  · exact h0 p hp (by linarith)
  exact hΦ.eqOn (D := False) (D' := False) (R := 0) (R' := 0) (fun h => h.elim) (fun h => h.elim) (fun p hp _ => G'.strip (holStrip_polar hh.1 (hh.2 (expPolar_mem_ball hp.le))) (G'.free_mem hx' hp.le) (.inr (.inr ⟨x', hx', _, expPolar_mem_ball hp.le, rfl⟩))) (fun p hp _ => h2 p hp) (fun p hp hp' => h0 p hp.le hp') p hp0
    (fun h => h.elim) fun h => h.elim

/-- **The necks of `S'_{r'}` which are chains of `S_r`.**  Let the interface pair `z'` of `B'` lie over a chain `w` of `B`, from the lower point of `z₀` to the upper point of `z`, and let its parameter be that of the chain.  Then the length of the neck of `z'` is the total length of the chain, the twist is the total twist up to an
integer, and `Φ` maps the two ends at `z'` to the two continued ends of the chain. -/
theorem link_neck (hs : C.StrFix T) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) {z' : IfacePair B'} {z₀ z : IfacePair B} (hx : ε z'.1.1 = z₀.1.1) (hy : ε z'.1.2 = z.1.2) {w : List (Step B)}
    (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1) (hT : ∀ σ ∈ w, CylOn B T σ) (hr : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (C'.rr z' i)) :
    ∀ᶠ i in l, ∀ Φ, IsLink C C' ε i Φ → (0 < C'.rr z' i → C'.len z' i = (C.tot' i z w).1 ∧ ∃ n : ℤ, C'.twi z' i = (C.tot' i z w).2 + n) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < C'.rr z' i → p.1 < (C.tot' i z w).1) → Φ (𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.1) p)) = 𝓕.prP (C.pp i) (C.walkPt i w z₀.1.1 p)) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → (0 < C'.rr z' i → p.1 < (C.tot' i z w).1) → Φ (𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.2) p)) = 𝓕.prP (C.pp i) (C.backPt i z w p) := by
  have hG := C.eventually_goodDom hs
  have hG' := C'.eventually_goodDom C'.strFix_empty
  filter_upwards [hG, hG', walkHol_walk hG w hw hT (walkHol_iface hG z true), backHol hG z w hw hT, C.walkPt_start w z₀.1.1 1, C.backPt_start z w hw 1 zero_le_one, C.eventually_tot' z w hw 1 zero_le_one, hr, pr_walk_same hG z w hw, backPt_cases hG z w hw] with i G G' h1 h2 h3 h4 h5 h6 h7 h8 Φ hΦ
  have hU : 0 < C'.rr z' i ↔ C.Unbroken' i z w := C.pos_iff G.nonneg h6
  have hlen : ∀ z, 0 < C.rr z i → 1 < C.len z i := fun z h => by have := G.len _ ((G.pos_iff z).1 h); change 2 < C.len z i at this; linarith
  have hlen' : 0 < C'.rr z' i → 1 < C'.len z' i := fun h => by have := G'.len _ ((G'.pos_iff z').1 h); change 2 < C'.len z' i at this; linarith
  have e1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.1) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p := fun p hp => by rw [← hx]; exact hD _ (pairPt_mem (B := B') (.inl z', false)) _ (expPolar_mem_ball hp)
  have e2 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.2) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1.2) p := fun p hp => by rw [← hy]; exact hD _ (pairPt_mem (B := B') (.inl z', true)) _ (expPolar_mem_ball hp)
  -- the ends near depth `0`
  have a1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < 1 → Φ (𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.1) p)) = 𝓕.prP (C.pp i) (C.walkPt i w z₀.1.1 p) := fun p hp hp' => by
    rw [h3 p hp'.le, hΦ.proj ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.1) p) (G'.polar_mem z' false hp fun h => hp'.trans (hlen' h)), e1 p hp]
    rw [e1 p hp]; exact G.polar_mem z₀ false hp fun h => hp'.trans (hlen _ h)
  have a2 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < 1 → Φ (𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.2) p)) = 𝓕.prP (C.pp i) (C.backPt i z w p) := fun p hp hp' => by
    rw [h4 p hp'.le, hΦ.proj ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.2) p) (G'.polar_mem z' true hp fun h => hp'.trans (hlen' h)), e2 p hp]
    rw [e2 p hp]; exact G.polar_mem z true hp fun h => hp'.trans (hlen _ h)
  -- the identity theorem
  have b1 := hΦ.eqOn (D := C.Unbroken' i z w) (D' := 0 < C'.rr z' i) (R := (C.tot' i z w).1) (R' := C'.len z' i) h5 hlen' (fun p hp hp' => G'.disc z' false hp.le hp')
    (fun p hp hp' => h1 p hp fun k1 k2 => hp' ⟨k1, k2⟩) (fun p hp hp' => a1 p hp.le hp')
  have b2 := hΦ.eqOn (D := C.Unbroken' i z w) (D' := 0 < C'.rr z' i) (R := (C.tot' i z w).1) (R' := C'.len z' i) h5 hlen' (fun p hp hp' => G'.disc z' true hp.le hp') h2 (fun p hp hp' => a2 p hp.le hp')
  have hsame : ∀ h : 0 < C'.rr z' i, ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < C'.len z' i → 𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.1) p) = 𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.2) ((C'.len z' i, C'.twi z' i) - p)) :=
    fun h p hp hp' => G'.pr_same true z' h hp hp'
  -- the lengths
  have key : 0 < C'.rr z' i → C'.len z' i = (C.tot' i z w).1 ∧ ∃ n : ℤ, C'.twi z' i = (C.tot' i z w).2 + n := fun h0 => by
    have hU0 := hU.1 h0
    have l1 := h5 hU0
    have l2 := hlen' h0
    set Δ : ℝ × ℝ := C.tot' i z w - (C'.len z' i, C'.twi z' i) with hΔ
    have hΔ1 : Δ.1 = (C.tot' i z w).1 - C'.len z' i := rfl
    have hΔ2 : Δ.2 = (C.tot' i z w).2 - C'.twi z' i := rfl
    -- the lower end, read from the upper points
    have r1 : ∀ q : ℝ × ℝ, 0 < C'.len z' i - q.1 → C'.len z' i - q.1 < (C.tot' i z w).1 → 0 < q.1 → Φ (𝓕'.prP (C'.pp i) ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart z'.1.2) q)) = 𝓕.prP (C.pp i) (C.backPt i z w (q + Δ)) := fun q k1 k2 k3 => by
      have c1 := hsame h0 ((C'.len z' i, C'.twi z' i) - q) k1 (by change C'.len z' i - q.1 < _; linarith)
      have c2 := b1 ((C'.len z' i, C'.twi z' i) - q) k1 (fun _ => by change C'.len z' i - q.1 < _; linarith) (fun _ => k2)
      rw [sub_sub_cancel] at c1
      refine (congrArg Φ c1).symm.trans (c2.trans ((h7 hU0 _ k1 k2).trans ?_))
      congr 2; rw [hΔ]; abel
    rcases le_or_gt (C.tot' i z w).1 (C'.len z' i) with hc | hc
    · -- the neck of `z'` is not shorter
      let q : ℝ × ℝ := (C'.len z' i - 1 / 2, 0)
      have k1 : (q + Δ).1 = (C.tot' i z w).1 - 1 / 2 := by change C'.len z' i - 1 / 2 + ((C.tot' i z w).1 - C'.len z' i) = _; ring
      have k2 : q.1 = C'.len z' i - 1 / 2 := rfl
      have c1 := r1 q (by linarith) (by linarith) (by linarith)
      have c2 := b2 (q + Δ) (by linarith) (fun _ => by linarith) (fun _ => by linarith)
      have c3 := hΦ.emb.injective (c1.trans c2.symm)
      have c4 := G'.eq_of_disc z' true (p := q) (q := q + Δ) (by linarith) (fun _ => by linarith) (by linarith) (fun _ => by linarith) c3
      obtain ⟨n, hn⟩ := eq_add_int_of_polar_eq (pairPt_mem (B := B') (.inl z', true)) (by linarith) (by linarith) c4
      have n1 : q.1 = (q + Δ).1 := by have := congrArg Prod.fst hn; exact this
      have n2 : q.2 = q.2 + Δ.2 + n := by have := congrArg Prod.snd hn; exact this
      exact ⟨by linarith, n, by linarith⟩
    · -- the neck of `z'` is shorter
      exfalso
      have hy0 : 0 < C.rr z i → (0 : ℝ) < C.len z i := fun h => by linarith [hlen _ h]
      have lim1 : Tendsto (fun t : ℝ => 𝓕.prP (C.pp i) (C.backPt i z w (((t, 0) : ℝ × ℝ) + Δ))) (𝓝[>] 0) (𝓝 (𝓕.prP (C.pp i) (C.backPt i z w Δ))) := by
        have k1 := (h2 Δ (by linarith) (fun _ => by linarith)).1.continuousAt
        have k2 : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ) + Δ) (𝓝 0) (𝓝 Δ) := by
          have : Continuous fun t : ℝ => ((t, 0) : ℝ × ℝ) + Δ := by fun_prop
          have h := this.tendsto 0
          rwa [show ((0, 0) : ℝ × ℝ) + Δ = Δ from zero_add Δ] at h
        exact (k1.tendsto.comp k2).mono_left nhdsWithin_le_nhds
      have lim2 : Tendsto (fun t : ℝ => 𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, true))) (t, 0))) (𝓝[>] 0) (𝓝 (𝓕.prP (C.pp i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (.inl z, true))) (0, 0)))) := by
        have k1 := (G.disc z true (p := (0, 0)) le_rfl hy0).1.continuousAt
        have k2 : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0)) := (by fun_prop : Continuous fun t : ℝ => ((t, 0) : ℝ × ℝ)).tendsto 0
        exact (k1.tendsto.comp k2).mono_left nhdsWithin_le_nhds
      have e := tendsto_nhds_unique (lim2.congr' ?_) lim1
      swap
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        have c1 := r1 (t, 0) (by change 0 < C'.len z' i - t; linarith [ht.2]) (by change C'.len z' i - t < _; linarith [ht.1]) ht.1
        rw [← c1, a2 (t, 0) ht.1.le ht.2, h4 (t, 0) ht.2.le]; rfl
      rcases h8 hU0 Δ (by linarith) (by linarith) with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · rw [c1] at e
        have c3 := G.eq_of_zero z true (G.polar_mem z true (p := Δ) (by linarith) fun _ => c2) rfl e
        have := (polar_inj_pair (hB := hB) (p := ((0 : ℝ), (0 : ℝ))) le_rfl (by linarith : 0 ≤ Δ.1) c3).2
        change (0 : ℝ) = Δ.1 at this
        linarith
      · have c3 := G.eq_of_zero z true c1 rfl e
        have c4 : B.floor ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (pairPt (B := B) (.inl z, true))) (0, 0)) = B.floor z.1.2 := congrArg Fin.val (flo_polar 𝓕.𝔅 hB (x := z.1.2) ((mem_pts_iff hB).2 (pairPt_mem (B := B) (.inl z, true))) le_rfl)
        rw [← c3, c4] at c2
        exact lt_irrefl _ c2
  refine ⟨key, fun p hp hp' => ?_, fun p hp hp' => ?_⟩
  · rcases hp.eq_or_lt with hp0 | hp0
    · exact a1 p hp (by linarith)
    · exact b1 p hp0 (fun h => by rw [(key h).1]; exact hp' h) fun h => hp' (hU.2 h)
  · rcases hp.eq_or_lt with hp0 | hp0
    · exact a2 p hp (by linarith)
    · exact b2 p hp0 (fun h => by rw [(key h).1]; exact hp' h) fun h => hp' (hU.2 h)

end FamConv

end SFT
