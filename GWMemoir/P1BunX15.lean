import GWMemoir.P1BunX14

/-!
# The neck part of a fibre map: the operator

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

* `p1bx15_GaP_anti`, `p1bx15_GaM_anti`: the forms on the necks are anti-linear for `J₀`;
* **`p1bx15_exists_neck`**: for a family of domain maps with neck data and a change `g` of the target,
  a family of fibre maps, sc-smooth with its `[1]`-part across `a = 0`, which takes the
  representative of an anti-linear pair `F` to the representative of `U ν` with
  `ν = θ Γ(gE^±) dg W^±(D ·) dD` on the parts of the two spheres used by the target, `θ` the cut-off
  `GWMemoir.p1bxTh S` near the node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Points of the neck -/

/-- A point above the height `H(S)`, `S ≥ 1`, other than `e₂`, is a point of the neck. -/
lemma p1bx15_point {S : ℝ} (hS : 1 ≤ S) {z : S2} (hz : z ≠ pt 2) (h : p1nnHs S < p1nsHt z) :
    ∃ p : ℝ × ℝ, zyPS p = z ∧ S < p.1 := by
  have hn : z ≠ -pt 2 := by
    rintro rfl
    have h1 : p1nnHs 1 ≤ p1nnHs S := p1nnHs_mono' hS
    linarith [p1bx11_Hs1, p1nsHt_neg_two]
  have h0 : nodeU_chart z ≠ 0 := by
    intro h0
    refine hz ?_
    have h1 := nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff z).2 hn)
    rw [h0] at h1
    rw [← h1, ← p1cd_chi_pt2]
    exact nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2))
  obtain ⟨p, hp, -⟩ := p1bz11_exists_PS hn h0
  refine ⟨p, hp, ?_⟩
  rw [← hp, zyPS, p1nsHt_polar] at h
  by_contra hc
  exact absurd h (not_lt.2 (p1nnHs_mono' (not_lt.1 hc)))

lemma p1bx15_isOff {x : twoSpheres.S} (hx : ∀ p ∈ twoSpheres.nodes, x ∉ p) :
    x ≠ (Sum.inl (pt 2) : S2 ⊕ S2) ∧ x ≠ (Sum.inr (pt 2) : S2 ⊕ S2) :=
  ⟨fun h => hx s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (h ▸ Sym2.mem_mk_left _ _),
    fun h => hx s(Sum.inl (pt 2), Sum.inr (pt 2)) rfl (h ▸ Sym2.mem_mk_right _ _)⟩

/-! ## 2. The forms are anti-linear -/

section Anti

variable {Q P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {G : Set Q} {κ : Q → P} {aS aT : Q → ℂ} {D C : Q → S2D} {B : Set P} {N : ℕ}
  {h₁ : ℝ} {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ} (H : P1bxNeck G κ aS aT D C B N h₁ Ψp Ψm)
  {g : HolAutS2} {O : Set E2} {Ge : E2 → E2} (Tg : P1bxTg g.φ O Ge) {S₀ S : ℝ}
  (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S) {q : Q} (hq : q ∈ G) {η : Section E2 twoSpheres}
  (hreg : P1bxReg O S₀ (aS q) η) (hbig : aS q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (aS q))
  {F : Form E2 twoSpheres}
  (hF : IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X))

include H Tg hS₀ hS hq hreg hbig hF

theorem p1bx15_GaP_anti (hD : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y).comp (jStdMap y) =
      (jStdMap (D q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y)) {p : ℝ × ℝ} (hp : S < p.1)
    (hW : zyPS p ∈ p1bxWp (aT q)) : P1bxAt (p1bxGaP g (D q) (aS q) η F) (zyPS p) := by
  have ex : ((p.1 - (h₁ + 1)) + h₁ + 1, p.2) = p := Prod.ext (by change p.1 - (h₁ + 1) + h₁ + 1 = p.1; ring) rfl
  obtain ⟨r1, r2, r3⟩ := H.regP hq hS₀ hS hbig (x := (p.1 - (h₁ + 1), p.2)) (by change S < p.1 - (h₁ + 1) + h₁ + 1; linarith)
    (by change zyPS ((p.1 - (h₁ + 1)) + h₁ + 1, p.2) ∈ _; rwa [ex])
  have e := r3.self_of_nhds
  change D q (zyPS ((p.1 - (h₁ + 1)) + h₁ + 1, p.2)) = _ at e
  rw [ex] at e
  obtain ⟨h1, h2⟩ := hreg.1 _ (Ψp (κ q, (p.1 - (h₁ + 1), p.2))).2 r1 (r2.imp_right fun h => h.2)
  have h3 := Tg.src _ h2
  rw [(φp).left_inv h1] at h3
  refine p1bx13_GaP_at _ (H.lt_half q hq) hF hD ?_ ?_ ?_ ?_
  · rw [e]; exact h1
  · rw [e]; exact h3
  · rw [e]; exact zyPS_ne_pt2 _
  · rw [e]; exact p1bx14_chi (by linarith) _

theorem p1bx15_GaM_anti (hD : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (C q) y).comp (jStdMap y) =
      (jStdMap (C q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (C q) y)) {p : ℝ × ℝ} (hp : S < p.1)
    (hW : zyPS p ∈ p1bxWm (aT q)) : P1bxAt (p1bxGaM g (C q) (aS q) η F) (zyPS p) := by
  have ex : (h₁ - (h₁ + 1 - p.1) + 1, - -p.2) = p :=
    Prod.ext (by change h₁ - (h₁ + 1 - p.1) + 1 = p.1; ring) (neg_neg _)
  obtain ⟨r1, r2, r3⟩ := H.regM hq hS₀ hS hbig (x := (h₁ + 1 - p.1, -p.2))
    (by change S < h₁ - (h₁ + 1 - p.1) + 1; linarith)
    (by change zyPS (h₁ - (h₁ + 1 - p.1) + 1, - -p.2) ∈ _; rwa [ex])
  have e := r3.self_of_nhds
  change C q (zyPS (h₁ - (h₁ + 1 - p.1) + 1, - -p.2)) = _ at e
  rw [ex] at e
  obtain ⟨h1, h2⟩ := hreg.2 _ (Ψm (κ q, (h₁ + 1 - p.1, -p.2))).2 r1 (r2.imp_right fun h => h.2)
  have h3 := Tg.src _ h2
  rw [(φp).left_inv h1] at h3
  refine p1bx13_GaM_at _ (H.lt_half q hq) hF hD ?_ ?_ ?_ ?_
  · rw [e]; exact h1
  · rw [e]; exact h3
  · rw [e]; exact zyPS_ne_pt2 _
  · by_cases h0 : aS q = 0
    · exact Or.inl h0
    · right
      set y := Ψm (κ q, (h₁ + 1 - p.1, -p.2)) with hy
      rw [e, zyI_PS (p1bx11_mem (H.lt_half q hq) h0), show glLength (aS q) + 2 - (1 - y.1, -y.2).1 =
        (glLength (aS q) + y.1) + 1 by change glLength (aS q) + 2 - (1 - y.1) = _; ring]
      exact p1bx14_chi (by linarith [(r2.resolve_left h0).2]) _

end Anti

/-! ## 3. The operator -/

section Neck

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hs1 : ∀ j, A.s0 j = 1)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom ℂ EU) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "rep0" => IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "v2" => valCLM (2 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
set_option hygiene false in
local notation "ξs" => p1bxXs C.δ C.h0 C.hmono hA hD
set_option hygiene false in
local notation "Us" => p1bxUo C.δ C.h0 C.hmono (p1bvA0 C) 0
set_option hygiene false in
local notation "F0" => fibreSc p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono (p1bv_cst_dense C)
set_option hygiene false in
local notation "N1" => p1bxN1 C.δ C.h0 C.hmono (Module.finrank ℝ E2)

/-- The node blocks on the space of sections. -/
def p1bxNBo : ScOperator EU (p1ndtD2 C.δ C.h0 C.hmono) :=
  (p1nexNB C.δ C.h0 C.hmono).comp (p1ncbIncl (p1n_isScSubspace_Eu hA C.δ C.h0 C.hmono hD))

/-- The node pair is an sc-smooth map. -/
theorem p1bx15_isScSmooth_Xs {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0}
    (hb : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth) {G : Set QQ} (hG : IsOpen G) :
    IsScSmooth (E := parDom ℂ EU) (F := p1bxPr C.δ C.h0 C.hmono 2) G fun q => ξs b₀ q.2 := by
  have hGd : IsScDomain (parDom ℂ EU) G := (relOpen_of_isOpen hG).isScDomain
  have h1 : IsScSmooth (E := parDom ℂ EU) (F := p1ndtD2 C.δ C.h0 C.hmono) G
      fun q => p1nexNB C.δ C.h0 C.hmono 0 q.2.1 :=
    ((p1bxNBo C hA hD).comp ((ScBanach.const ℂ).prodSndOp EU)).isScSmooth hGd
  have hc : IsScSmooth (E := parDom ℂ EU) (F := p1ndtD2 C.δ C.h0 C.hmono) G fun _ => b₀ := by
    refine IsScSmooth.of_contDiffOn_levels hGd
      (fun m _ _ => (p1ndtD2 C.δ C.h0 C.hmono).mem_smooth_iff.1 hb m) fun m => ?_
    obtain ⟨y, hy⟩ := (p1ndtD2 C.δ C.h0 C.hmono).mem_smooth_iff.1 hb m
    exact contDiffOn_const.congr fun z _ => levelMap_eq_of_toBase_eq hy
  exact (((p1bxRe C.δ C.h0 C.hmono).isScSmooth (isScDomain_univ _)).comp hGd (isScDomain_univ _)
    (h1.add hGd hc) fun _ _ => mem_univ _)

/-- The extension from the necks takes its values in the fibre. -/
theorem p1bx15_Em_mem {S : ℝ} (hS : P1bx9Disc (p1bvA0 C) S) (hS2 : 2 ≤ S)
    (hC1 : ∀ o, C.A.s0 o = 1) (h₁ : ℝ) (om : ((N1).prod (N1)) 0) :
    p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C) 0 om ∈
      fibreSpace p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono := by
  obtain ⟨ν, hν, hr, -⟩ := p1bxEm_exists C.δ C.h0 C.hmono h₁ (p1bvA0_std C) hC1 hS hS2 om ∅ ∅ 0 0
    (fun z hz => hz.elim) (fun z hz => hz.elim)
    (Eventually.of_forall fun q hq => hq.elim) (Eventually.of_forall fun q hq => hq.elim)
  exact formsSub_le _ _ _ _ _ ⟨ν, hν, hr⟩

variable {G : Set QQ} {κ : QQ → P} {aT : QQ → ℂ} {D Cm : QQ → S2D} {B : Set P} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ} (H : P1bxNeck G κ (fun q : QQ => q.1) aT D Cm B N h₁ Ψp Ψm)
  {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
  {g : HolAutS2} {O : Set E2} {Ge : E2 → E2} (Tg : P1bxTg g.φ O Ge) {S₀ S : ℝ}
  (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S)

include hC1 hs1 H hb₀ Tg hS₀ hS

/-- **The neck part.** -/
theorem p1bx15_exists_neck (hG : IsOpen G) (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    (hκ : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const P) G κ)
    (hdisc : P1bx9Disc (p1bvA0 C) S)
    (hsm : ∀ q ∈ G, P1bxSmN C.δ C.h0 C.hmono hA hD q.2)
    (hreg : ∀ q ∈ G, P1bxReg O S₀ q.1 (ηe q.2))
    (hbig : ∀ q ∈ G, q.1 ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength q.1)
    (hDh : ∀ q ∈ G, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y).comp (jStdMap y) =
      (jStdMap (D q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y))
    (hCh : ∀ q ∈ G, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm q) y).comp (jStdMap y) =
      (jStdMap (Cm q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm q) y)) :
    ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0,
      P1BvFib (V := ℂ) (W := EU) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
        IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
        repC (F : Form E2 sphTree2.X) w.1 → ∃ ν : Form E2 twoSpheres,
          IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν ∧
          repC (p1bvUf ν : Form E2 sphTree2.X) (T q w).1 ∧
          (∀ z ∈ p1bxWp (aT q), ν (Sum.inl z) = p1bxTh S z • p1bxGaP g (D q) q.1 (ηe q.2) F z) ∧
          ∀ z ∈ p1bxWm (aT q), ν (Sum.inr z) = p1bxTh S z • p1bxGaM g (Cm q) q.1 (ηe q.2) F z := by
  classical
  have hS1 : 1 ≤ S := by have := H.one_le; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hS2 : 2 ≤ S := by have := H.one_le; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  obtain ⟨Dn, hDn⟩ := p1bv_exists_dn C
  obtain ⟨Up, hUp⟩ := p1bv_exists_up C
  have hGd : IsScDomain (parDom ℂ EU) G := (relOpen_of_isOpen hG).isScDomain
  have hfst : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const ℂ) G fun q => q.1 :=
    ((ScBanach.const ℂ).prodFstOp EU).isScSmooth hGd
  have hξ := p1bx15_isScSmooth_Xs C hA hD hbs hG
  have hF := contDiff_p1bxFc Tg.smooth
  let Em := scCodRestrict (p1bv_cst_dense C) (p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C))
    (p1bx15_Em_mem C hdisc hS2 hC1 h₁)
  let NP : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1bxNP (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF Ψp q.1 (κ q) (ξs b₀ q.2)
  let NM : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1bxNM (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF Ψm q.1 (κ q) (ξs b₀ q.2)
  have hNP : P1BvFib (V := ℂ) (W := EU) G NP :=
    p1bxNP_fib (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF hG H.mapP hfst H.lt_half hκ
      H.maps hξ
  have hNM : P1BvFib (V := ℂ) (W := EU) G NM :=
    p1bxNM_fib (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF hG H.mapM hfst H.lt_half hκ
      H.maps hξ
  let Pm : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] ((N1).prod (N1)) 0 :=
    fun q => ((inlSc (N1) (N1)) 0).comp (NP q) + ((inrSc (N1) (N1)) 0).comp (NM q)
  have hPm : P1BvFib (V := ℂ) (W := EU) G Pm :=
    ((P1BvFib.op hG (inlSc (N1) (N1))).comp hG hNP).add hG
      ((P1BvFib.op hG (inrSc (N1) (N1))).comp hG hNM)
  let Ed := (p1bxUo C.δ C.h0 C.hmono (p1bvA0 C)).comp Dn
  refine ⟨fun q => ((Up.comp Em) 0).comp ((Pm q).comp (Ed 0)),
    (P1BvFib.op hG (Up.comp Em)).comp hG (hPm.comp hG (P1BvFib.op hG Ed)), ?_⟩
  intro q hq F w hFa hr
  have hw := hDn F w hr
  set u := Us (Dn 0 w) with hu
  set om : ((N1).prod (N1)) 0 := (NP q u, NM q u) with hom
  have hPu : Pm q u = om := by
    refine Prod.ext ?_ ?_
    · exact add_zero (NP q u)
    · exact zero_add (NM q u)
  set γp := p1bxGaP g (D q) q.1 (ηe q.2) F with hγp
  set γm := p1bxGaM g (Cm q) q.1 (ηe q.2) F with hγm
  have a1 := p1bx14_GaP_ae C hC1 hA hD hs1 H hb₀ Tg hS₀ hS hq (hsm q hq) (hreg q hq) (hbig q hq)
    hFa hw
  have a2 := p1bx14_GaM_ae C hC1 hA hD hs1 H hb₀ Tg hS₀ hS hq (hsm q hq) (hreg q hq) (hbig q hq)
    hFa hw
  obtain ⟨ν, n1, n2, n3, n4⟩ := p1bxEm_exists C.δ C.h0 C.hmono h₁ (p1bvA0_std C) hC1 hdisc hS2 om
    (p1bxWp (aT q) \ {pt 2}) (p1bxWm (aT q) \ {pt 2}) γp γm (fun z hz h => by
      obtain ⟨p, rfl, hp⟩ := p1bx15_point hS1 hz.2 h
      exact p1bx15_GaP_anti H Tg hS₀ hS hq (hreg q hq) (hbig q hq) hFa (hDh q hq) hp hz.1)
    (fun z hz h => by
      obtain ⟨p, rfl, hp⟩ := p1bx15_point hS1 hz.2 h
      exact p1bx15_GaM_anti H Tg hS₀ hS hq (hreg q hq) (hbig q hq) hFa (hCh q hq) hp hz.1)
    (by
      filter_upwards [(Neck.measurePreserving_shT (1 + h₁) 0).quasiMeasurePreserving.ae a1]
        with p h1 hW hp k
      have e : ((Neck.shT (1 + h₁) 0 p).1 + h₁ + 1, (Neck.shT (1 + h₁) 0 p).2) = (p.1, Neck.rot 0 p.2) :=
        Prod.ext (by change p.1 - (1 + h₁) + h₁ + 1 = p.1; ring) rfl
      rw [e] at h1
      rw [p1bx11_PS_rot, p1bx11_DS_rot, sub_zero] at h1
      exact h1 hW.1 (by change S < p.1 - (1 + h₁) + h₁ + 1; linarith) k)
    (by
      filter_upwards [(measurePreserving_rfT (1 + h₁) 0).quasiMeasurePreserving.ae a2]
        with p h1 hW hp k
      obtain ⟨m, hm⟩ := Neck.rot_int p.2 0
      have e : (h₁ - (rfT (1 + h₁) 0 p).1 + 1, -(rfT (1 + h₁) 0 p).2) =
          (p.1, p.2 + ((-m : ℤ) : ℝ)) :=
        Prod.ext (by change h₁ - (1 + h₁ - p.1) + 1 = p.1; ring)
          (by change -(Neck.rot p.2 0) = _; rw [hm]; push_cast; ring)
      rw [e] at h1
      rw [zyPS_add_int, zyDS_add_int] at h1
      exact h1 hW.1 (by change S < h₁ - (1 + h₁ - p.1) + 1; linarith) k)
  let ν' : Form E2 twoSpheres := fun x => match x with
    | Sum.inl z => if z = pt 2 then p1bxTh S z • γp z else ν (Sum.inl z)
    | Sum.inr z => if z = pt 2 then p1bxTh S z • γm z else ν (Sum.inr z)
  have l1 : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inl z) = ν (Sum.inl z) := fun z hz => if_neg hz
  have l2 : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inr z) = ν (Sum.inr z) := fun z hz => if_neg hz
  refine ⟨ν', ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := p1bx15_isOff hx
    have e : ν' x = ν x := by
      rcases x with z | z
      · exact l1 z fun h => h1 (congrArg Sum.inl h)
      · exact l2 z fun h => h2 (congrArg Sum.inr h)
    rw [e]
    exact n1 x hx
  · refine hUp ν' _ ?_
    have e : (Em 0 (Pm q (Ed 0 w))).1 = p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C) 0 om :=
      congrArg (p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C) 0) hPu
    refine p1bx13_modify (p1bvA0_std C) hdisc (ν := ν) ?_ l1 l2
    exact e ▸ n2
  · by_cases h : z = pt 2
    · exact if_pos h
    · exact (l1 z h).trans (n3 z ⟨hz, h⟩)
  · by_cases h : z = pt 2
    · exact if_pos h
    · exact (l2 z h).trans (n4 z ⟨hz, h⟩)

end Neck

end GWMemoir
