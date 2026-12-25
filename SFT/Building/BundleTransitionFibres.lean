import SFT.Building.BundleTransitionPairs
import SFT.Building.BundleTransitionFrame

/-!
# The transitions of the strong bundles over the charts at buildings: the proof

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2, 11.3 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6,
Proposition 3.39; blueprint for the stable buildings, 14.5.

* `hatOp_eq_zero`: `ρ_a ξ` depends only on the values of `ξ` at the points with `s < R/2 + 1`.
* `scFibMap_of_family`: a smooth family of operators with sc-smooth parameters is sc-smooth for both filtrations.
* `isScSmooth_pars`: the parameters `(θ, a, a', v, v')` are sc-smooth.
* **`ChartData.FormData.hasFibreMaps`**: near every point the isomorphisms `Φ_p : Ψ(p) → Ψ'(f(p))` are represented on the fibres by the operators `ρ_{a'(f(p))} ∘ B(θ, a, a', v, v') ∘ C(p)`. Here `C(p)`
  is the change of the fibre (`exists_fibreChange`) and `B` transports the forms (`exists_transportOp`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem

/-! ## 1. The hat retraction and the values at the points with `s < R/2 + 1` -/

section Hat

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {W : EndSystem X}
  {I : Type} [Fintype I] (N : W.Necks I) {ι : Type} [Fintype ι] (e : F ≃L[ℝ] (ι → ℝ)) {β : ℝ → ℝ} (hβ : IsCutoff β) {a : I → ℂ} (ha : a ∈ polydisc I)
include ha

/-- **`ρ_a ξ` depends only on the values of `ξ` at the points with `s < R/2 + 1`.** -/
theorem hatOp_eq_zero {ξ : (W.cform hJ 2 le_rfl) 0} (h0 : ∀ y ∉ W.pts, y ∈ N.mid a → (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ = 0) :
    N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ = 0 := by
  refine eq_zero_of_hatOp hJ N e hβ ha (N.hatOp_idem le_rfl e hβ (fun _ _ _ => rfl) ha 0 ξ) fun y hy hm => ?_
  by_cases hac : y ∈ N.active a
  swap
  · rw [N.hatOp_off (B := EndBundle.const W J₀ hJ) (hℓ := le_rfl) (e := e) (hβ := hβ) a 0 ξ hac, h0 y hy hm]
  obtain ⟨i, hi, hb⟩ := mem_iUnion₂.1 hac
  obtain ⟨b, hb⟩ : ∃ b, y ∈ N.disc (i, b) := hb.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hR := EndSystem.ten_lt ha hi
  obtain ⟨p, hp, rfl⟩ := N.exists_polar (q := (i, b)) hb fun h => hy (h ▸ N.mem _)
  have hs := (Necks.polar_mem_below hi b hp (Necks.NeckGluing.mid_pos ha)).1 hm
  have h1 := (N.hat_neck hJ e hβ ha hi b ξ (t := p.2) hp).1 (by linarith)
  have h2 : N.hatPlus β a i b (fun y => (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ) p.1 p.2 = 0 := by
    have e1 : N.neckVal (i, b) (fun y => (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ) (p.1, p.2) = 0 :=
      congrArg (fun T : E2 →L[ℝ] F => T (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) p))) (h0 _ hy hm)
    unfold Necks.hatPlus
    rw [e1, smul_zero, zero_sub, neg_eq_zero]
    by_cases h3 : glLength (a i) - p.1 < glLength (a i) / 2 + 1
    · have h4 : 0 ≤ glLength (a i) - p.1 := by linarith
      have e2 : N.neckVal (i, !b) (fun y => (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ) (glLength (a i) - p.1, glTwist (a i) - p.2) = 0 :=
        congrArg (fun T : E2 →L[ℝ] F => T (X.ds (N.φ (i, !b)) (X.polar (N.φ (i, !b)) (glLength (a i) - p.1, glTwist (a i) - p.2))))
          (h0 _ ((N.disk (i, !b)).polar_notMem (p := (_, _)) h4) ((Necks.polar_mem_below (p := (_, _)) hi (!b) h4 (Necks.NeckGluing.mid_pos ha)).2 h3))
      rw [e2, smul_zero]
    · rw [hβ.zero_of_ge (by linarith), zero_smul]
  rw [h2, smul_zero] at h1
  have hd := N.disk (i, b)
  have h4 : (EndBundle.const W J₀ hJ).ev le_rfl 0 (X.polar (N.φ (i, b)) p) (N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ) (X.ds (N.φ (i, b)) (X.polar (N.φ (i, b)) p)) = 0 := h1
  rw [← EndBundle.antiForm_eq ((EndBundle.const W J₀ hJ).ev_mem_forms _).1 (hd.polar_notMem hp) hd.hol (hd.polar_mem hp) (by rw [hd.apply_polar hp]; exact expPolar_ne_zero p), h4, map_zero]

theorem hatOp_congr {ξ ξ' : (W.cform hJ 2 le_rfl) 0} (h0 : ∀ y ∉ W.pts, y ∈ N.mid a → (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ = (EndBundle.const W J₀ hJ).ev le_rfl 0 y ξ') :
    N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ = N.hatOp (EndBundle.const W J₀ hJ) le_rfl e hβ a 0 ξ' :=
  sub_eq_zero.1 ((map_sub _ ξ ξ').symm.trans (hatOp_eq_zero hJ N e hβ ha fun y hy hm => by rw [map_sub, h0 y hy hm, sub_self]))

end Hat

/-! ## 2. Families of operators -/

/-- **A smooth family of operators, with sc-smooth parameters**, is sc-smooth for both filtrations. -/
theorem scFibMap_of_family {E G G' : ScBanach} {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {D : Set P} (hD : IsOpen D) {T : P → ScOperator G G'}
    (hT : ∀ n, IsScFam n P G G' D T) {a : E 0 → P} (ha : IsScSmooth (F := ScBanach.const P) U a) (haD : MapsTo a U D) : ScFibMap (E := E) (F := G) (F' := G') U fun u => T (a u) 0 where
  zero := by
    have hd := (hU.prod_univ G).isScDomain
    exact isScSmooth_family_comp hd hD hT (IsScSmooth.comp hd hU.isScDomain ha ((E.prodFstOp G).isScSmooth hd) fun _ h => h.1) ((E.prodSndOp G).isScSmooth hd) fun y hy => haD hy.1
  one := by
    have hd := (hU.prod_univ G.shift).isScDomain
    refine ⟨fun y => T (a y.1) 1 y.2, isScSmooth_family_comp hd hD (fun n => (hT n).shift) (IsScSmooth.comp hd hU.isScDomain ha ((E.prodFstOp G.shift).isScSmooth hd) fun _ h => h.1)
      ((E.prodSndOp G.shift).isScSmooth hd) fun y hy => haD hy.1, fun u _ ξ => (T (a u)).toBase_comm 1 ξ⟩

/-- A pair of sc-smooth functions with values in finite dimensional spaces. -/
theorem isScSmooth_constPair {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {f : E 0 → V} {g : E 0 → V'} (hf : IsScSmooth (F := ScBanach.const V) U f) (hg : IsScSmooth (F := ScBanach.const V') U g) :
    IsScSmooth (F := ScBanach.const (V × V')) U fun x => (f x, g x) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ V'
  exact IsScSmooth.comp hU (isScDomain_univ _) ((constProdOp V V').isScSmooth (isScDomain_univ _)) (hf.scPair hU hg) (mapsTo_univ _ _)

/-! ## 3. The parameters -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X X' : ChartData δ}

theorem glueOpen_of_tgtSet {p : X.Sp 0} (hp : p ∈ X.tgtSet) : p.1 ∈ glueOpen X.hB :=
  (hatDom_subset X.hB (tauDom_subset_hatDom X.𝓕.𝔅 X.L X.hB X.hβ (tgtRet_subset hp))).1

/-- The gluing parameters `a(p)` are sc-smooth. -/
theorem isScSmooth_hatPar_of {Z : ScBanach} {U : Set (Z 0)} (hU : IsScDomain Z U) {f : Z 0 → X.Sp 0} (hf : IsScSmooth (F := X.Sp) U f) (h : ∀ p ∈ U, (f p).1 ∈ glueOpen X.hB) :
    IsScSmooth (F := ScBanach.const (X.Srf.nodes → ℂ)) U fun p => hatPar (f p).1 :=
  IsScSmooth.comp hU (isScDomain_open (isOpen_glueOpen X.hB)) isScSmooth_hatPar
    (IsScSmooth.comp hU (isScDomain_univ _) ((ScBanach.prodFstOp _ _).isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)) h

/-- **The parameters `(θ, a, a', v, v')` are sc-smooth.** -/
theorem isScSmooth_pars {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set (X.Sp 0)} (hU : IsScDomain X.Sp U) (h : ∀ p ∈ U, p.1 ∈ glueOpen X.hB) {f : X.Sp 0 → X'.Sp 0}
    (hf : IsScSmooth (F := X'.Sp) U f) (h' : ∀ p ∈ U, (f p).1 ∈ glueOpen X'.hB) {θ : X.Sp 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) U θ) :
    IsScSmooth (F := ScBanach.const (Pars P X X')) U (pars θ (fun p => p) f) := by
  have a1 := isScSmooth_hatPar_of hU (isScSmooth_id hU) h
  have a2 := isScSmooth_hatPar_of hU hf h'
  have a3 : IsScSmooth (F := ScBanach.const X.VS) U fun p => p.2 := (ScBanach.prodSndOp _ _).isScSmooth hU
  have a4 : IsScSmooth (F := ScBanach.const X'.VS) U fun p => (f p).2 := IsScSmooth.comp hU (isScDomain_univ _) ((ScBanach.prodSndOp _ _).isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)
  exact isScSmooth_constPair hU (isScSmooth_constPair hU hθ a1) (isScSmooth_constPair hU a2 (isScSmooth_constPair hU a3 a4))

/-! ## 4. The transitions on the fibres -/

namespace FormData

/-- **The operator `ρ_{a'} ∘ B ∘ C` represents `Φ`**, if `C` is the change of the fibre and `B` transports the forms. -/
theorem represents_comp (D : X.FormData) (D' : X'.FormData) {p : X.Sp 0} {p' : X'.Sp 0} {hp : p ∈ X.O} {hp' : p' ∈ X'.O} (Φ : Building.Iso (glued p hp) (glued p' hp')) {g : RN X.N → RN X'.N} (hg : ContDiff ℝ ∞ g)
    (hgL : ∀ q, g (X.L.emb q) = X'.L.emb q) {C : X.Fm 0 →L[ℝ] (formSc X'.N δ X.hB) 0}
    (hC : ∀ ξ, ∀ y ∉ X.Wt.pts, y ∈ X.Nk.kept (hatPar p.1) → evF 0 y (C ξ) = (cxD g (wAt X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p) p.1 X.β y)).comp (evF 0 y ξ)) {B : (formSc X'.N δ X.hB) 0 →L[ℝ] X'.Fm 0}
    (hB : ∀ v η', TransRel (mulI (RN X'.N)) Φ (fun y => evF 0 y v) η' → ∀ y ∈ X'.Nk.mid (hatPar p'.1), evF 0 y (B v) = η' y) :
    Represents D D' Φ ((hatRho X'.𝓕.𝔅 X'.hB X'.hβ (hatPar p'.1) 0).comp (B.comp C)) := by
  intro ξ
  obtain ⟨η, h1, h2⟩ := exists_transRel D D' Φ hg hgL ξ (hC ξ.1)
  have h3 : hatRho X'.𝓕.𝔅 X'.hB X'.hβ (hatPar p'.1) 0 (B (C ξ.1)) = η.1 :=
    (hatOp_congr mulI_mulI X'.Nk (crdCx X'.N) X'.hβ (hatPar_mem (mem_hatDom hp')) fun y _ hm => hB _ _ h2 y hm).trans (hatRho_of_mem η.2)
  have h4 : ((hatRho X'.𝓕.𝔅 X'.hB X'.hβ (hatPar p'.1) 0).comp (B.comp C)) ξ.1 = η.1 := h3
  exact ⟨h4 ▸ η.2, (congrArg _ (Subtype.ext h4)).trans h1⟩

theorem nonneg_of_relOpen {U : Set (X.Sp 0)} (h : IsRelOpenInQuadrant X.Sp {p | ∀ m, 0 ≤ p.1.1 m} U) {p : X.Sp 0} (hp : p ∈ U) : ∀ m, 0 ≤ p.1.1 m := by
  obtain ⟨O, -, rfl⟩ := h.relOpen; exact hp.2

/-- **A relatively open set** on which the parameters are sc-smooth. -/
theorem exists_parsDom {N : Set (X.Sp 0)} {f : X.Sp 0 → X'.Sp 0} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {θ : X.Sp 0 → P} (hN : IsOpen N)
    (hfs : IsScSmooth (F := X'.Sp) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f) (hθs : IsScSmooth (F := ScBanach.const P) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) θ) (hf : ∀ p ∈ X.O ∩ N, f p ∈ X'.O) :
    ∃ G : Set (X.Sp 0), IsRelOpenInQuadrant X.Sp {p | ∀ m, 0 ≤ p.1.1 m} G ∧ G ⊆ X.tgtSet ∩ N ∧ X.O ∩ N ⊆ G ∧ IsScSmooth (F := ScBanach.const (Pars P X X')) G (pars θ (fun p => p) f) := by
  have r1 : IsRelOpenInQuadrant X.Sp {p | ∀ m, 0 ≤ p.1.1 m} (X.tgtSet ∩ N) := relOpen_tgtSet.inter_isOpen hN
  have e1 : X.tgtSet ∩ N ⊆ N ∩ {p | ∀ m, 0 ≤ p.1.1 m} := fun p hp => ⟨hp.2, nonneg_of_relOpen r1 hp⟩
  have r2 := r1.inter_preimage (continuousOn_of_isScSmooth (IsScSmooth.of_subset r1.isScDomain e1 hfs)) ((isOpen_glueOpen X'.hB).preimage continuous_fst)
  exact ⟨_, r2, inter_subset_left, fun p hp => ⟨⟨mem_tgtSet hp.1, hp.2⟩, (hatDom_subset X'.hB (mem_hatDom (hf p hp))).1⟩,
    isScSmooth_pars r2.isScDomain (fun p hp => glueOpen_of_tgtSet hp.1.1) (IsScSmooth.of_subset r2.isScDomain (inter_subset_left.trans e1) hfs) (fun p hp => hp.2)
      (IsScSmooth.of_subset r2.isScDomain (inter_subset_left.trans e1) hθs)⟩

/-- **The transitions of the bundles are sc-smooth on the fibres.** -/
theorem hasFibreMaps (D : X.FormData) (D' : X'.FormData) : D.HasFibreMaps D' := by
  intro N f P _ _ _ θ hN hfs hθs hf Φ hΦ p₀ hp₀
  obtain ⟨G, r2, hG, mO, s1⟩ := exists_parsDom hN hfs hθs hf
  let t₀ : ↥(X.O ∩ N) := ⟨p₀, hp₀⟩
  have c1 : ContinuousAt (pars (fun t : ↥(X.O ∩ N) => θ t.1) (fun t => t.1) fun t => f t.1) t₀ :=
    ((continuousOn_of_isScSmooth s1).comp_continuous continuous_subtype_val fun t => mO t.2).continuousAt
  obtain ⟨M, B, hM, hM₀, hB, hBv⟩ := exists_transportOp (hp := fun t : ↥(X.O ∩ N) => t.2.1) (hp' := fun t => hf t.1 t.2) (Φ := Φ) (mulI_mulI (V := RN X'.N)) D D' c1 (hΦ t₀)
  obtain ⟨g, hg, hgL⟩ := exists_contDiff_extension D.proper X'.L.smooth
  obtain ⟨C, hC, hCv⟩ := exists_fibreChange (X := X) hg
  -- the neighbourhood
  have hW : IsOpen (M ∩ {q : Pars P X X' | q.2.1 ∈ polydisc X'.Srf.nodes}) := hM.inter ((isOpen_polydisc X'.Srf.nodes).preimage (continuous_fst.comp continuous_snd))
  obtain ⟨hq, O, hO, hOe⟩ := r2.inter_preimage (continuousOn_of_isScSmooth s1) hW
  obtain ⟨V, hV, hV₀⟩ := (mem_nhds_subtype _ _ _).1 hBv
  obtain ⟨V', hV', hVo, hV₀'⟩ := _root_.mem_nhds_iff.1 hV
  have r3 : IsRelOpenInQuadrant X.Sp {p | ∀ m, 0 ≤ p.1.1 m} (O ∩ V' ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨hq, _, hO.inter hVo, rfl⟩
  have e3 : ∀ p ∈ O ∩ V' ∩ {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m}, p ∈ G ∧ pars θ (fun p => p) f p ∈ M ∧ hatPar (f p).1 ∈ polydisc X'.Srf.nodes := fun p hp => by
    have : p ∈ O ∩ {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := ⟨hp.1.1, hp.2⟩
    rw [← hOe] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hp₀' : p₀ ∈ O := by
    have : p₀ ∈ O ∩ {p : X.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := by
      rw [← hOe]; exact ⟨mO hp₀, hM₀, hatPar_mem (mem_hatDom (hf p₀ hp₀))⟩
    exact this.1
  have s2 : IsScSmooth (F := ScBanach.const (Pars P X X')) (O ∩ V' ∩ {p | ∀ m, 0 ≤ p.1.1 m}) (pars θ (fun p => p) f) := IsScSmooth.of_subset r3.isScDomain (fun p hp => (e3 p hp).1) s1
  have s3 : IsScSmooth (F := ScBanach.const (X'.Srf.nodes → ℂ)) (O ∩ V' ∩ {p | ∀ m, 0 ≤ p.1.1 m}) fun p => hatPar (f p).1 :=
    isScSmooth_contDiffOn_comp r3.isScDomain s2 isOpen_univ (contDiff_fst.comp contDiff_snd).contDiffOn fun _ _ => mem_univ _
  have f1 := ScFibMap.comp r3 (relOpen_const hM) s2 (fun p hp => (e3 p hp).2.1) hB (ScFibMap.mono relOpen_tgtSet r3 (fun p hp => (hG (e3 p hp).1).1) hC)
  have f2 : ScFibMap (E := X.Sp) (F := X'.Fm) (F' := X'.Fm) (O ∩ V' ∩ {p | ∀ m, 0 ≤ p.1.1 m}) fun p => hatRho X'.𝓕.𝔅 X'.hB X'.hβ (hatPar (f p).1) 0 :=
    scFibMap_of_family r3 (isOpen_polydisc _) (X'.Nk.isScFam_hatOp _ le_rfl (crdCx X'.N) X'.hβ) s3 fun p hp => (e3 p hp).2.2
  refine ⟨O ∩ V', hO.inter hVo, ⟨hp₀', hV₀'⟩, _, ScFibMap.comp r3 r3 (isScSmooth_id r3.isScDomain) (mapsTo_id _) f2 f1, fun t ht => ?_⟩
  exact represents_comp D D' (Φ t) hg hgL (fun ξ => (hCv t.1 t.2.1 ξ).1) (hV₀ (hV' ht.2))

end FormData

end ChartData

end SFT
