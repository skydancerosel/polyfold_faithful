import GWMemoir.P1Kd4
import GWMemoir.P1BunU17

/-!
# The bundles with forms over two charts on the chain at the objects with two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70), Lemma 3.17 and Theorem 1.12 (p. 9), for two twisted charts on the
chain of three spheres, near an object with two nodes.

* `P1bucRad.mono`, `P1bucRad.pair`: the bound of the radius for the fibre maps;
* **`p1kd5_geo`**: forms related by the fibre maps are carried to each other by the pull-back along
  the isomorphism of the objects, over all four types;
* **`p1kd5_forms`**: the fibre maps near an object with two nodes;
* **`p1kd5_locAt`**: the local comparison of the bundles at the objects with two nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The radius -/

section Rad

variable {C : NTChart chain3 ntCentre3} {hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e}
  {h1 : ∀ j, C.A.s0 j = 1}

lemma P1bucRad.mono {r r' : ℝ} (h : P1bucRad C hσ h1 r) (hr : r' ≤ r) : P1bucRad C hσ h1 r' := by
  obtain ⟨As, rb, h1, h2⟩ := h
  exact ⟨As, rb, h1, fun x hx => h2 x (hx.trans_le hr)⟩

/-- Two radii have the same atlas and the same bound. -/
lemma P1bucRad.pair {r r' : ℝ} (h : P1bucRad C hσ h1 r) (h' : P1bucRad C hσ h1 r') :
    ∃ (As : SectionAtlas (E := E2) sphere3 ncMU) (rb : ℝ), DiscsInCharts As ∧
      (∀ x : (ntEuSc C) 0, ‖x‖ < r → P1bucSrad hσ h1 As rb x ∧ P1bucSm hσ h1 x) ∧
      ∀ x : (ntEuSc C) 0, ‖x‖ < r' → P1bucSrad hσ h1 As rb x ∧ P1bucSm hσ h1 x := by
  rcases le_total r r' with hr | hr
  · obtain ⟨As, rb, h1, h2⟩ := h'
    exact ⟨As, rb, h1, fun x hx => h2 x (hx.trans_le hr), h2⟩
  · obtain ⟨As, rb, h1, h2⟩ := h
    exact ⟨As, rb, h1, h2, fun x hx => h2 x (hx.trans_le hr)⟩

end Rad

/-! ## 2. The marked points -/

section Mark

variable {β : ℝ → ℝ} {A A' : P1hdTw chain3.X} {eA eB eC eE : p1Conf3} {a a' : ℂ × ℂ}
  {u u' : chain3.X.S → S2} (H : P1hvTw β A A' eA eB eC eE a a' u u') (τ : Equiv.Perm (Fin 3))
  (i : Fin 3)

include H

/-- The marked points of type `01`. -/
lemma p1kd5_mk01 (h₂ : a.2 ≠ 0) : Sum.map (p1Mob eA) (p1Mob eB)
    (p1cdZ01 (nodeSa_c a'.2) (p1cdLab τ i)) = p1cdZ01 (nodeSa_c a.2) (p1cdLab τ i) := by
  have hr0 : gwIso_R (pt 0) = pt 0 := by
    rw [← nodeSa_chi_symm_one, p1cg_R_chi one_ne_zero, inv_one]
  have hB0 : p1Mob eB (pt 0) = pt 0 := by
    have k := H.compat (pt 0)
    rw [hr0, H.markE] at k
    rw [← gwIso_R_R (p1Mob eB (pt 0)), ← k, hr0]
  rw [p1cdLab_apply]
  obtain ⟨p1, p2⟩ := p1cc_P_eq (nodeSa_c_ne_zero a.2)
  obtain ⟨p1', p2'⟩ := p1cc_P_eq (nodeSa_c_ne_zero a'.2)
  generalize τ i = j
  fin_cases j
  · change Sum.inr (p1Mob eB (p1cdP (nodeSa_c a'.2))) = (Sum.inr (p1cdP (nodeSa_c a.2)) : S22)
    rw [p1, p1', ← gwIso_R_R (p1Mob eB _), ← H.compat, gwIso_R_R, H.conj h₂, H.markC.1]
  · change Sum.inr (p1Mob eB (p1cdQ (nodeSa_c a'.2))) = (Sum.inr (p1cdQ (nodeSa_c a.2)) : S22)
    rw [p2, p2', ← gwIso_R_R (p1Mob eB _), ← H.compat, gwIso_R_R, H.conj h₂, H.markC.2]
  · change Sum.inr (p1Mob eB (pt 0)) = (Sum.inr (pt 0) : S22)
    rw [hB0]

/-- The marked points of type `10`. -/
lemma p1kd5_mk10 : Sum.map (p1Mob eE) (p1Mob eC)
    (p1cdZ10 (nodeSa_c a'.1) (p1cdLab τ i)) = p1cdZ10 (nodeSa_c a.1) (p1cdLab τ i) := by
  rw [p1cdLab_apply]
  generalize τ i = j
  fin_cases j
  · change Sum.inr (p1Mob eC (pt 0)) = (Sum.inr (pt 0) : S22)
    rw [H.markC.1]
  · change Sum.inr (p1Mob eC (pt 1)) = (Sum.inr (pt 1) : S22)
    rw [H.markC.2]
  · change Sum.inl (p1Mob eE (pt 0)) = (Sum.inl (pt 0) : S22)
    rw [H.markE]

/-- The marked points of type `11`. -/
lemma p1kd5_mk11 (h₂ : a.2 ≠ 0) : p1Mob eE (p1cdW (nodeSa_c a'.1) (nodeSa_c a'.2) (p1cdLab τ i)) =
    p1cdW (nodeSa_c a.1) (nodeSa_c a.2) (p1cdLab τ i) := by
  rw [p1cdLab_apply]
  obtain ⟨p1, p2⟩ := p1cc_V_eq (c := nodeSa_c a.2)
  obtain ⟨p1', p2'⟩ := p1cc_V_eq (c := nodeSa_c a'.2)
  generalize τ i = j
  fin_cases j
  · change p1Mob eE (nodeU_chart.symm (nodeSa_c a'.2)) = nodeU_chart.symm (nodeSa_c a.2)
    rw [p1, p1', H.conj h₂, H.markC.1]
  · change p1Mob eE (nodeU_chart.symm (-Complex.I * nodeSa_c a'.2)) =
      nodeU_chart.symm (-Complex.I * nodeSa_c a.2)
    rw [p2, p2', H.conj h₂, H.markC.2]
  · change p1Mob eE (nodeU_chart.symm 1) = nodeU_chart.symm 1
    rw [nodeSa_chi_symm_one, H.markE]

end Mark

/-! ## 3. The pull-back over the four types -/

section Geo

variable (C : NTChart chain3 ntCentre3) {A A' : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)}
  {eA eB eC eE : p1Conf3} {a a' : ℂ × ℂ} {η η' : Section E2 chain3.X}

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The pull-back of forms along the isomorphisms of the objects** of two twisted charts, over
the four types: forms which are related by `P1hnCond` for the changes of target of the twists are
carried to each other. -/
theorem p1kd5_geo (hη : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ w,
      p1byU η (NTSph.comp chain3.k v w) ∈ (φp).source)
    (hη' : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ w,
      p1byU η' (NTSph.comp chain3.k v w) ∈ (φp).source)
    (H : P1hvTw stdCutoff A A' eA eB eC eE a a' (p1byU η) (p1byU η'))
    (K : P1kdDisc A A' eA eB eC eE a a')
    (Q : P1bucGeo (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a') {w w' : (ntFib C) 0}
    (hT : ∀ F : Form E2 chain3.X, IsAntiOff jStd chain3.X ntCentre3.fold F → repC F w.1 →
      ∃ F' : Form E2 chain3.X, repC F' w'.1 ∧
        P1hnCond (p1hnGP a'.1 (p1hn13G A A' 0 eA) (p1hn13G A A' 1 eB))
          (p1hnGM a'.1 (p1hn13G A A' 0 eA) (p1hn13G A A' 1 eB))
          (p1hnGP a'.2 (fun y => p1hn13G A A' 1 eB (gwIso_R y)) (p1hn13G A A' 2 eC))
          (p1hnGM a'.2 (fun y => p1hn13G A A' 1 eB (gwIso_R y)) (p1hn13G A A' 2 eC))
          (p1bxMd eA) (p1bxMd eB) (p1bxMd eC) (p1bxMd eE) a a' (p1byU η) (p1byU η')
          (p1bucL η F) (p1bucL η' F'))
    {d : ℝ} {α α' : StableMap omS2 3 3 d} (huniq : ∀ g g' : α.Iso α', g = g')
    (hp' : a'.1 ≠ 0 → P1cdPar (nodeSa_c a'.1)) (hq' : a'.2 ≠ 0 → P1cdPar (nodeSa_c a'.2))
    {ζ : Form E2 α.dom} (hζ : P1kdOut C A τ a η w α ζ) (g : α.Iso α') :
    P1kdInt C A' τ a' η' w' α' (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨ρ, ρ', r, hA, hA', D, D1, D2, n, n'⟩ := K
  have n₁ : ‖a.1‖ < 1 / 2 := (norm_fst_le a).trans_lt n
  have n₂ : ‖a.2‖ < 1 / 2 := (norm_snd_le a).trans_lt n
  have n₁' : ‖a'.1‖ < 1 / 2 := (norm_fst_le a').trans_lt n'
  have n₂' : ‖a'.2‖ < 1 / 2 := (norm_snd_le a').trans_lt n'
  have Gc := p1hn8_gcp (GA := p1hn13G A A' 0 eA) (GB := p1hn13G A A' 1 eB)
    (GC := p1hn13G A A' 2 eC) (a' := a') n₁' n₂'
  have hB := hη 1 (by decide)
  have hB' := hη' 1 (by decide)
  have hC' := hη' 2 (by decide)
  refine ⟨fun h₁' h₂' => ?_, fun h₁' h₂' => ?_, fun h₁' h₂' => ?_, fun h₁' h₂' => ?_⟩
  · have h₁ := H.z₁.1 h₁'
    have h₂ := H.z₂.1 h₂'
    obtain ⟨F, ⟨F1, F2⟩, F3⟩ := hζ.t00 h₁ h₂
    obtain ⟨F', k1, k2⟩ := hT F F1 F2
    refine ⟨F', k1, p1hn12_geo00 huniq Gc k2 hB hB' hC' Q h₁ h₂ τ (H.fixA h₁) (H.idB h₁)
      (H.idC h₂) (c := A.c) (c' := A'.c) (fun z => p1hn13_00A h₁' z)
      (fun z => p1hn13_00B h₂' (H.idB h₁) z) (fun z => ?_) (fun x => ?_) F3 g⟩
    · have e := p1hn13_00C (A := A) (A' := A') (eB := eB) (eC := eC) h₂' n₂' z
      rw [H.idC h₂] at e; exact e
    · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
      rw [p1clsChainD_comp]
      fin_cases v
      · exact H.mapA h₁ z
      · exact H.mapB h₁ h₂ z
      · exact H.mapC h₂ z
  · have h₁ := H.z₁.1 h₁'
    have h₂ : a.2 ≠ 0 := fun k => h₂' (H.z₂.2 k)
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := hζ.t01 h₁ h₂
    obtain ⟨F', k1, k2⟩ := hT F F1 F2
    have hA0 := p1cdAdm01 (hq' h₂')
    have hm' : P1NMarkAdm fun i => p1cdZ01 (nodeSa_c a'.2) (p1cdLab τ i) :=
      ⟨hA0.inj.comp (p1cdLab τ).injective, fun _ => hA0.not_nodal _, p1co01F_ghost τ (hq' h₂')⟩
    obtain ⟨d1, d2, d3⟩ := D2 h₂
    exact ⟨hm', F', k1, p1hn12_geo01 huniq Gc k2 hB hB' Q h₁ h₂ hm hm' (H.fixA h₁) (H.idB h₁ _)
      (fun i => p1kd5_mk01 H τ i h₂) (c := p1hhC01 A a.2) (c' := p1hhC01 A' a'.2)
      (fun z => p1hn13_00A h₁' z)
      (fun z => p1hn13_01 hA hA' D.dE D.dC (D.conj₂ h₂) D.compat h₂' n₂' d1 d2 d3 z)
      (fun z => H.mapA h₁ z) (fun z => H.map01 h₁ h₂ z) F3 g⟩
  · have h₁ : a.1 ≠ 0 := fun k => h₁' (H.z₁.2 k)
    have h₂ := H.z₂.1 h₂'
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := hζ.t10 h₁ h₂
    obtain ⟨F', k1, k2⟩ := hT F F1 F2
    have hA0 := p1cdAdm10 (hp' h₁')
    have hm' : P1NMarkAdm fun i => p1cdZ10 (nodeSa_c a'.1) (p1cdLab τ i) :=
      ⟨hA0.inj.comp (p1cdLab τ).injective, fun _ => hA0.not_nodal _, p1co10F_ghost τ (hp' h₁')⟩
    obtain ⟨d1, d2, d3⟩ := D1 h₁
    exact ⟨hm', F', k1, p1hn12_geo10 huniq Gc k2 hB hB' hC' Q h₁ h₂ hm hm' (H.fixE h₂) (H.idC h₂ _)
      (fun i => p1kd5_mk10 H τ i) (c := p1hhC10 A a.1) (c' := p1hhC10 A' a'.1)
      (fun z => p1hn13_10 hA hA' D.compat D.dA D.dB (D.conj₁ h₁) h₁ h₁' n₁ n₁' d1 d2 d3 h₂' n₂' z)
      (fun z => p1hn13_00C h₂' n₂' z)
      (fun z => H.map10 h₁ h₂ z) (fun z => by rw [H.idC h₂]; exact H.mapC h₂ z) F3 g⟩
  · have h₁ : a.1 ≠ 0 := fun k => h₁' (H.z₁.2 k)
    have h₂ : a.2 ≠ 0 := fun k => h₂' (H.z₂.2 k)
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := hζ.t11 h₁ h₂
    obtain ⟨F', k1, k2⟩ := hT F F1 F2
    have hm' : Injective fun i => p1cdW (nodeSa_c a'.1) (nodeSa_c a'.2) (p1cdLab τ i) :=
      (p1cdW_injective (hp' h₁') (hq' h₂')).comp (p1cdLab τ).injective
    obtain ⟨d1, d2, d3⟩ := D1 h₁
    obtain ⟨e1, e2, e3⟩ := D2 h₂
    exact ⟨hm', F', k1, p1hn12_geo11 huniq Gc k2 hB hB' Q h₁ h₂ hm hm'
      (fun i => p1kd5_mk11 H τ i h₂) (c := p1hhC11 A a.1 a.2) (c' := p1hhC11 A' a'.1 a'.2)
      (fun z => p1hn13_11 hA hA' D.dE D.dC (D.conj₂ h₂) D.compat D.dA D.dB (D.conj₁ h₁) h₁ h₁' n₁
        n₁' d1 d2 d3 h₂' n₂' e1 e2 e3 z) (fun z => H.map11 h₁ h₂ z) F3 g⟩

end Geo

/-! ## 4. The fibre maps near an object with two nodes -/

section Forms

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (hL : C.L = p1NLoc)

/-- Isomorphisms between objects of a chart and other objects are unique. -/
lemma p1kd5_uniq {D : P1hhDat} (h : P1hhOK C D) (y : p1hhO C isCutoff_stdCutoff D)
    {β : StableMap omS2 3 3 (C.δ 0)} (g g' : (p1hhObj h y).Iso β) : g = g' := by
  have h := p1hh_aut h y (g.trans g'.symm)
  refine StableMap.Iso.ext fun x => ?_
  have h1 : g'.φ.φ.symm (g.φ.φ x) = x := congrArg (fun k => (StableMap.Iso.φ k).φ x) h
  exact (g'.φ.φ.apply_symm_apply (g.φ.φ x)).symm.trans (congrArg g'.φ.φ h1)

include hσ h1 hL in
set_option maxHeartbeats 1600000 in
-- the lift, the data of the fibre maps and the four cases of the forms are combined
/-- **The fibre maps near an object with two nodes and the pull-back of forms.** -/
theorem p1kd5_forms {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) : ∃ ρ > 0, ∀ (D D' : P1hhDat)
    (h : P1hhOK C D) (h' : P1hhOK C D'), D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    P1bucRad C hσ h1 D.r → P1bucRad C hσ h1 D'.r →
    ∀ (x : p1hhO C isCutoff_stdCutoff D) (x' : p1hhO C isCutoff_stdCutoff D'),
      x.1.1.1 = 0 → x.1.1.2 = 0 → Nonempty ((p1hhObj h x).Iso (p1hhObj h' x')) →
      ∃ (G : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)) (b : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × ℂ)
        (T : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G ∧ x.1 ∈ G ∧
        IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × ℂ)) G b ∧ b x.1 = 0 ∧
        P1BvFib (V := ℂ × ℂ) (W := ntEuSc C) (X := ntFib C) (Y := ntFib C) G T ∧
        ∀ (y : p1hhO C isCutoff_stdCutoff D) (y' : p1hhO C isCutoff_stdCutoff D'), y.1 ∈ G →
          Nonempty ((p1hhObj h y).Iso (p1hhObj h' y')) → y'.1.1 = b y.1 ∧
          ∀ (g : (p1hhObj h y).Iso (p1hhObj h' y')) (w : (ntFib C) 0)
            (ζ : Form E2 (p1hhObj h y).dom),
            P1kdOut C D.A D.lab y.1.1 (ntKEta C y.1.2) w (p1hhObj h y) ζ →
            P1kdInt C D'.A D'.lab y'.1.1 (ntKEta C y'.1.2) (T y.1 w) (p1hhObj h' y')
              (g.symm.φ.pullbackForm ζ) := by
  obtain ⟨ρ, hρ, key⟩ := p1kd3_exists_tr hσ h1 hW
  refine ⟨ρ, hρ, fun D D' h h' hr hr' hl hR hR' x x' h₁ h₂ hi => ?_⟩
  obtain ⟨f⟩ := hi
  obtain ⟨hlab, h₁', h₂', e, he⟩ := p1hv4_iso_zero h h' hL x x' hl h₁ h₂ f
  have hx := p1hh_norm_lt x
  have hx' := p1hh_norm_lt x'
  obtain ⟨AB, K1, K2, Dp, Dm, M, Vw, L1, L2, Ep, Em, M', Vw', N, g₁, g₂, Λg, W, q, X, Tr, hX0, hFs,
    hF⟩ := key D.A D'.A (hx.trans_le hr) (hx'.trans_le hr') he
      (fun p hp => h'.nondeg hσ h1 hL hx' hp) hx' D'.spos
  obtain ⟨As, rb, hAs, k1, k2⟩ := hR.pair hR'
  have e0 : x.1 = ((0 : ℂ × ℂ), x.1.2) := Prod.ext (Prod.ext h₁ h₂) rfl
  obtain ⟨G, T, G1, G2, G3, G4, G5⟩ := p1hn9_core hσ h1 hAs Tr rfl (p1hnSrad_of hσ h1 As (k1 _ hx).1)
    (by rw [hX0]; exact p1hnSrad_of hσ h1 As (k2 _ hx').1) (k1 _ hx).2
  have hGd := p1nsi_isScDomain (Y := parDom (ℂ × ℂ) (ntEuSc C)) G1
  refine ⟨G, fun z => ((q z).1, (q z).2.1), T, G1, by rw [e0]; exact G2, ?_, ?_, G4,
    fun y y' hy hyy => ?_⟩
  · exact IsScSmooth.comp hGd (isScDomain_univ (parDom (ℂ × ℂ) (ntEuSc C)))
      (((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth (isScDomain_univ _))
      (hFs.of_subset hGd G3) (mapsTo_univ _ _)
  · change ((q x.1).1, (q x.1).2.1) = 0
    rw [e0, Tr.q_zero]; rfl
  obtain ⟨m1, m2, m3, m4⟩ := hF y.1 (G3 hy)
  let y₂ : p1hhO C isCutoff_stdCutoff D' := ⟨(((q y.1).1, (q y.1).2.1), X y.1), m1, m2⟩
  have hiso : Nonempty ((p1hhObj h y).Iso (p1hhObj h' y₂)) := p1hv4_iso_of_rel h h' hL y y₂ hlab m3
  obtain rfl : y₂ = y' := by
    obtain ⟨i1⟩ := hiso
    obtain ⟨i2⟩ := hyy
    exact (p1hh_iso_iff h' h1 hL _ _).1 ⟨i1.symm.trans i2⟩
  refine ⟨rfl, fun g w ζ hζ => ?_⟩
  obtain ⟨Q, hT⟩ := G5 y.1 hy
  rw [hlab]
  have hU : ∀ x : (ntEuSc C) 0, p1ccUx x = p1byU (ntKEta C x) := fun x => (p1buc9_U x).symm
  rw [hU, hU] at m3
  exact p1kd5_geo C (fun v hv w => p1by_src_ghost _ hv w) (fun v hv w => p1by_src_ghost _ hv w)
    m3 m4 Q (fun F F1 F2 => hT F w F1 F2) (p1kd5_uniq h y)
    (fun h0 => p1cdPar_c h0 (p1hh_half₁ y₂)) (fun h0 => p1cdPar_c h0 (p1hh_half₂ y₂)) hζ g

end Forms

/-! ## 5. The condition at the objects with two nodes -/

section Half

variable {C : NTChart chain3 ntCentre3} {D D' : P1hhDat} (F : P1hzFit C D.r) (F' : P1hzFit C D'.r)
  (h : P1hhOK C D) (h' : P1hhOK C D')

local notation "OC" => p1hhO C isCutoff_stdCutoff D
local notation "OC'" => p1hhO C isCutoff_stdCutoff D'
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C)

/-- **From the fibre maps on the forms to the fibre maps of the charts.** -/
theorem p1kd5_half {G₀ : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0)}
    {b : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → ℂ × ℂ}
    {T : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0} (x : ULift.{1} OC)
    (g1 : IsOpen G₀) (g2 : x.down.1 ∈ G₀)
    (g3 : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := ScBanach.const (ℂ × ℂ)) G₀ b)
    (g4 : ‖b x.down.1‖ < (ΦC).r)
    (g5 : P1BvFib (V := ℂ × ℂ) (W := ntEuSc C) (X := ntFib C) (Y := ntFib C) G₀ T)
    (g6 : ∀ (y : OC) (y' : OC'), y.1 ∈ G₀ → Nonempty ((p1hhObj h y).Iso (p1hhObj h' y')) →
      y'.1.1 = b y.1 ∧ ∀ (g : (p1hhObj h y).Iso (p1hhObj h' y')) (w : (ntFib C) 0)
        (ζ : Form E2 (p1hhObj h y).dom),
        P1kdOut C D.A D.lab y.1.1 (ntKEta C y.1.2) w (p1hhObj h y) ζ →
        P1kdInt C D'.A D'.lab y'.1.1 (ntKEta C y'.1.2) (T y.1 w) (p1hhObj h' y')
          (g.symm.φ.pullbackForm ζ)) :
    P1kaHalf (W := ntEuSc C) (Φ := ΦC) (fun y : ULift.{1} OC => p1hhObj h y.down)
      (fun y v ζ => (p1hzAt F h y.down).Rep v ζ) (W' := ntEuSc C) (Φ' := ΦC)
      (fun y : ULift.{1} OC' => p1hhObj h' y.down)
      (fun y v ζ => (p1hzAt F' h' y.down).Rep v ζ) x := by
  set Φ := ΦC with hΦ
  set G : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) := G₀ ∩ b ⁻¹' {z | ‖z‖ < Φ.r} with hGdef
  have hGo : IsOpen G := g3.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage g1
    (isOpen_lt continuous_norm continuous_const)
  have hxG : x.down.1 ∈ G := ⟨g2, g4⟩
  have hGd := p1nsi_isScDomain (Y := parDom (ℂ × ℂ) (ntEuSc C)) hGo
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc C) Φ hGo
    (g3.of_subset hGd inter_subset_left) fun q hq => hq.2
  have hT := g5.mono hGo (G' := G) inter_subset_left
  refine ⟨G, fun q => (Φ.P (b q) 0 : Φ.X 0 →L[ℝ] Φ.X 0).comp (T q), hGo, hxG,
    P1BvFib.comp hGo hP hT, fun y y' hy hyy => ?_⟩
  obtain ⟨k1, k2⟩ := g6 y.down y'.down hy.1 hyy
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change Φ.P y'.down.1.1 0 (Φ.P (b y.down.1) 0 (T y.down.1 ζ)) = Φ.P (b y.down.1) 0 (T y.down.1 ζ)
    rw [k1]
    exact Φ.idem _ hy.2 (T y.down.1 ζ)
  · obtain ⟨m1, m2⟩ := p1kd4_out F h y.down v ζ hv
    refine p1kd4_in F' h' y'.down (T y.down.1 v.1.down) (t v) _ ?_ (fun z => ?_) ?_
    · refine (ht v).trans ?_
      change Φ.P (b y.down.1) 0 _ = _
      rw [← k1]; rfl
    · have hh := NodalSurface.Iso.pullbackForm_mem jStd f.symm.φ (x := z) (m1 _)
      have e : (p1hhObj h y.down).u (f.symm.φ.φ z) = (p1hhObj h' y'.down).u z := f.symm.comm z
      rw [e] at hh
      exact hh
    · exact k2 f _ ζ m2

/-- **The bundles with forms over two charts on the chain are locally comparable at the objects
with two nodes**: near such an object the pull-back of the `(0,1)`-forms along the unique
isomorphisms is a local strong bundle isomorphism over the local sc-diffeomorphism of the bases. -/
theorem p1kd5_locAt (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) (h1 : ∀ j, C.A.s0 j = 1)
    (hL : C.L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) : ∃ ρ > 0, ∀ (D D' : P1hhDat)
    (F : P1hzFit C D.r) (F' : P1hzFit C D'.r) (h : P1hhOK C D) (h' : P1hhOK C D'),
    D.r ≤ ρ → D'.r ≤ ρ → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    P1bucRad C hσ h1 D.r → P1bucRad C hσ h1 D'.r →
    ∀ (q : (p1kdB F h).O) (q' : (p1kdB F' h').O), (ULift.down q).1.1.1 = 0 →
      (ULift.down q).1.1.2 = 0 →
      Nonempty ((p1hhObj h (ULift.down q)).Iso (p1hhObj h' (ULift.down q'))) →
      P1zbLocAt (p1kdB F h) (p1kdB F' h') q q' := by
  obtain ⟨ρ, hρ, K⟩ := p1hv5_locAt hσ h1 hL hW isCutoff_stdCutoff
  obtain ⟨ρ', hρ', K'⟩ := p1kd5_forms hσ h1 hL hW
  refine ⟨min ρ ρ', lt_min hρ hρ', fun D D' F F' h h' hr hr' hl hR hR' q q' h₁ h₂ hi => ?_⟩
  obtain ⟨-, h₁', h₂', -⟩ := p1hv4_iso_zero h h' hL _ _ hl h₁ h₂ hi.some
  have hb := K D D' h h' (hr.trans (min_le_left _ _)) (hr'.trans (min_le_left _ _)) hl q q' h₁ h₂ hi
  obtain ⟨G, b, T, g1, g2, g3, g4, g5, g6⟩ := K' D D' h h' (hr.trans (min_le_right _ _))
    (hr'.trans (min_le_right _ _)) hl hR hR' _ _ h₁ h₂ hi
  obtain ⟨G', b', T', g1', g2', g3', g4', g5', g6'⟩ := K' D' D h' h (hr'.trans (min_le_right _ _))
    (hr.trans (min_le_right _ _)) (p1hv5_swap hl) hR' hR _ _ h₁' h₂' (hi.map fun f => f.symm)
  exact p1ka_locAt_of_halves (V := ℂ × ℂ) (V' := ℂ × ℂ) (p1kd_good F h) (p1kd_good F' h') hb
    (p1kd5_half F F' h h' q g1 g2 g3 (by rw [g4, norm_zero]; exact P1FibFam.r_pos _) g5 g6)
    (p1kd5_half F' F h' h q' g1' g2' g3' (by rw [g4', norm_zero]; exact P1FibFam.r_pos _) g5' g6')

end Half

end GWMemoir
