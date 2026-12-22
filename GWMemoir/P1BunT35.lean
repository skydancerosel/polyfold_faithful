import GWMemoir.P1BunT34
import GWMemoir.P1BunT27
import GWMemoir.P1NN87

/-!
# The fibre charts of the ghost-bubble charts `N_{s,j}`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4 (the bundle `W` over the
charts, pp. 101–121), §2.4 (Theorem 2.50, pp. 49–52), Theorem 1.9(ii) and (4.18) (p. 116).

The local fibre maps of `GWMemoir.P1BunT34` at the points of the overlap of `N_{s,j}` with the
smooth chart, and their assembly over the whole overlap.

* `p1bvPN s c`: the parameters `l = (a, w) ∈ ℝ⁸`, `w` the values at the marked points,
  `a(l) = a`, `N(l) = M_{p(w)}⁻¹ M_c`; `p1bvPN_smAt`: smooth where `0 < |a| < 1/2` and the triple
  is in `Conf₃`;
* `p1bv_exists_amb`: near a point of the overlap, `(a, η) ↦ (l, ξ)` is the restriction of an
  sc-smooth map `m` of the ambient space;
* `P1BvKN NF s j u L`: `L` maps the representatives of an anti-linear `F` to those of `NA F`;
* `P1BvKNi NF s j u M`: `M` maps the representatives of an anti-linear `ϖ` to those of `NB ϖ`;
* **`p1bv_exists_HN`**: `P1Bt5Amb` for `N_{s,j}`, with `P1BvKN` and `P1BvKNi` at every point of the
  overlap;
* **`p1bv_HN_sec`**: every such map satisfies the section condition of `P1Bt5Data`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The parameters -/

section Par

/-- **The parameters of `N_s` with centre `c`.** -/
def p1bvPN (s : Fin 3) (c : p1Conf3) : P1BvPar 8 where
  a l := (p1nsEnc.symm l).1
  N l := p1bu1Aut c (p1nsConf s c (p1nsEnc.symm l).2)

variable {s : Fin 3} {c : p1Conf3}

lemma p1bvPN_conf {l : Fin 8 → ℝ} (h : l ∈ p1nsLamU s c) :
    ContMDiffAt 𝓘(ℝ, Fin 8 → ℝ) p1I3 ∞
      (fun l : Fin 8 → ℝ => p1nsConf s c (p1nsEnc.symm l).2) l := by
  have h2 : ContDiff ℝ ∞ fun l : Fin 8 → ℝ => (p1nsEnc.symm l).2 :=
    contDiff_snd.comp p1nsEnc.symm.contDiff
  exact ContMDiffAt.comp (g := p1nsConf s c) (f := fun l : Fin 8 → ℝ => (p1nsEnc.symm l).2) l
    (contMDiffAt_p1nsConf s c h.2) h2.contMDiff.contMDiffAt

lemma p1bvPN_conf' {l : Fin 8 → ℝ} (h : l ∈ p1nsLamU s c) (w : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 8 → ℝ).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : (Fin 8 → ℝ) × S2 => p1nsConf s c (p1nsEnc.symm q.1).2) (l, w) :=
  ContMDiffAt.comp (g := fun l : Fin 8 → ℝ => p1nsConf s c (p1nsEnc.symm l).2)
    (f := fun q : (Fin 8 → ℝ) × S2 => q.1) (l, w) (p1bvPN_conf h) contMDiffAt_fst

section Gen

variable {EE HH M : Type} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HH]
  {I : ModelWithCorners ℝ EE HH} [TopologicalSpace M] [ChartedSpace HH M]

/-- `q ↦ M_{f(q)}⁻¹(g(q))` is `C^∞` at `q` for `f`, `g` `C^∞` there. -/
lemma p1bv_cmdAt_mobInv {f : M → p1Conf3} {g : M → S2} {q : M}
    (hf : ContMDiffAt I p1I3 ∞ f q) (hg : ContMDiffAt I 𝓘(ℝ, E2) ∞ g q) :
    ContMDiffAt I 𝓘(ℝ, E2) ∞ (fun q => p1MobInv (f q) (g q)) q := by
  have hp : ContMDiffAt I (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun q => ((f q, g q) : p1Conf3 × S2)) q :=
    hf.prodMk hg
  have h : ContMDiffAt I 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘ (fun q => ((f q, g q) : p1Conf3 × S2))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q (contMDiff_p1MobInv _) hp
  exact h

/-- `q ↦ M_{f(q)}(g(q))` is `C^∞` at `q` for `f`, `g` `C^∞` there. -/
lemma p1bv_cmdAt_mob {f : M → p1Conf3} {g : M → S2} {q : M}
    (hf : ContMDiffAt I p1I3 ∞ f q) (hg : ContMDiffAt I 𝓘(ℝ, E2) ∞ g q) :
    ContMDiffAt I 𝓘(ℝ, E2) ∞ (fun q => p1Mob (f q) (g q)) q := by
  have hp : ContMDiffAt I (p1I3.prod 𝓘(ℝ, E2)) ∞ (fun q => ((f q, g q) : p1Conf3 × S2)) q :=
    hf.prodMk hg
  have h : ContMDiffAt I 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘ (fun q => ((f q, g q) : p1Conf3 × S2))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q (contMDiff_p1Mob _) hp
  exact h

end Gen

lemma p1bvPN_sφ {l : Fin 8 → ℝ} (h : l ∈ p1nsLamU s c) (w : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 8 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin 8 → ℝ) × S2 =>
        p1MobInv (p1nsConf s c (p1nsEnc.symm q.1).2) (p1Mob c q.2)) (l, w) :=
  p1bv_cmdAt_mobInv (p1bvPN_conf' h w) (p1bv_cmdAt_mob contMDiffAt_const contMDiffAt_snd)

lemma p1bvPN_sψ {l : Fin 8 → ℝ} (h : l ∈ p1nsLamU s c) (w : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 8 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin 8 → ℝ) × S2 =>
        p1MobInv c (p1Mob (p1nsConf s c (p1nsEnc.symm q.1).2) q.2)) (l, w) :=
  p1bv_cmdAt_mobInv contMDiffAt_const (p1bv_cmdAt_mob (p1bvPN_conf' h w) contMDiffAt_snd)

/-- **The parameters are smooth on `p1nsLamU`.** -/
theorem p1bvPN_smAt {l : Fin 8 → ℝ} (h : l ∈ p1nsLamU s c) : (p1bvPN s c).SmAt l where
  ha := h.1
  sa := (contDiff_fst.comp p1nsEnc.symm.contDiff).contDiffAt
  sφ := p1bvPN_sφ h
  sψ := p1bvPN_sψ h

end Par

/-! ## 2. The point `(l, ξ)` as an sc-smooth map of the ambient space -/

section Amb

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- The parameters of a point of the overlap: they lie in `p1nsLamU`, `a(l) = a` and
`N(l) = M_p⁻¹ M_c` with `(p, ξ) = τ(a, η)`. -/
lemma p1bv_lam {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) :
    p1nsLamL hA δ h0 hmono hD s q.down.1 ∈ p1nsLamU s c ∧
      (p1bvPN s c).a (p1nsLamL hA δ h0 hmono hD s q.down.1) = q.down.1.1 ∧
      (p1bvPN s c).N (p1nsLamL hA δ h0 hmono hD s q.down.1) =
        p1bu1Aut c (p1nstTau (ΦN) (Φs) q).1 := by
  have ha0 := p1nst_V_ne_zero s h hS h1 hN hr' hrR' h₂ hq
  have hτ : p1Pt (p1nstTau (ΦN) (Φs) q).1 = p1nstEvG s c
      (p1nstEvLin hA δ h0 hmono hD s q.down.1) :=
    (p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hq).trans (p1nfEv_eq_G s c q.down.1)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [p1nsEnc_symm_lam]; exact p1ns_mem_t4kΛ q.down ha0
  · rw [p1nsEnc_symm_lam]; exact p1nsTri_mem s c hτ
  · change (p1nsEnc.symm _).1 = _
    rw [p1nsEnc_symm_lam]
  · change p1bu1Aut c (p1nsConf s c (p1nsEnc.symm _).2) = _
    rw [p1nsEnc_symm_lam, p1nsConf_eq s c hτ]

/-- **`(a, η) ↦ (l, ξ)` is the restriction of an sc-smooth map** of the ambient space, near every
point of the overlap. -/
theorem p1bv_exists_amb {q₀ : (ΦN).O} (hq₀ : q₀ ∈ p1nstV (ΦN) (Φs)) :
    ∃ G : Set ((parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0), IsOpen G ∧ q₀.down.1 ∈ G ∧
      ∃ m : (parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0 → (p1buCX As 8 δs h0s hmonos) 0,
        IsScSmooth (E := parDom ℂ (p1NEuSc hA δ h0 hmono hD))
          (F := p1buCX As 8 δs h0s hmonos) G m ∧
        ∀ q ∈ p1nstV (ΦN) (Φs), q.down.1 ∈ G →
          ((m q.down.1).1 : Fin 8 → ℝ) = p1nsLamL hA δ h0 hmono hD s q.down.1 ∧
          (m q.down.1).2 = (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1.1 := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  have ha0 := p1nst_V_ne_zero s h hS h1 hN hr' hrR' h₂ hq₀
  have ha₀ : q₀.down.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ q₀.down ha0
  obtain ⟨B, hBo, ha₀B, -, X, hXs, hXp⟩ :=
    p1ns_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s hmonos s ha₀
  set l₀ := p1nsLamL hA δ h0 hmono hD s q₀.down.1 with hl₀def
  have hl₀ : l₀ ∈ p1nsLamU s c := (p1bv_lam s h hS h1 hN hr' hrR' h₂ hq₀).1
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1nsLamU s c) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : (Fin 8 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 8 → ℝ) → ℝ) ⊆ p1nsLamU s c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  set g := p1nsCoefG s c As hρ hρs (p1nsMg_pos As hr')
  have hd := isScDomain_famDom (X := (p1NEuSc hA δ h0 hmono hD)) hBo
  set G : Set ((parDom ℂ (p1NEuSc hA δ h0 hmono hD)) 0) :=
    famDom (p1NEuSc hA δ h0 hmono hD) B ∩
      {x | dist (p1nsLamL hA δ h0 hmono hD s x) l₀ < R₁ / 4} with hGdef
  have hGo : IsOpen G := (hBo.preimage continuous_fst).inter
    (isOpen_lt ((p1nsLamL hA δ h0 hmono hD s).continuous.dist continuous_const) continuous_const)
  have hdG : IsScDomain (parDom ℂ (p1NEuSc hA δ h0 hmono hD)) G :=
    (relOpen_of_isOpen hGo).isScDomain
  have hFt : IsScSmooth (famDom (p1NEuSc hA δ h0 hmono hD) B)
      (fun x => p1nsF hAs GB δs h0s hmonos g (X x)) :=
    (p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
      (mapsTo_univ _ _)
  have hF2 : IsScSmooth (E := parDom ℂ (p1NEuSc hA δ h0 hmono hD))
      (F := blocks As δs h0s hmonos) G (fun x => (p1nsF hAs GB δs h0s hmonos g (X x)).1) :=
    ((p1ncbIncl (ncM_sectionsDense δs h0s hmonos As hAs)).isScSmooth (isScDomain_univ _)).comp
      hdG (isScDomain_univ _) (hFt.of_subset hdG inter_subset_left) (mapsTo_univ _ _)
  have hF1 : IsScSmooth (E := parDom ℂ (p1NEuSc hA δ h0 hmono hD))
      (F := ScBanach.const (Fin 8 → ℝ)) G (p1nsLamOp hA δ h0 hmono hD s 0) :=
    (p1nsLamOp hA δ h0 hmono hD s).isScSmooth hdG
  refine ⟨G, hGo, ⟨ha₀B, ?_⟩, _, hF1.scPair hdG hF2, fun q hq hqG => ⟨?_, ?_⟩⟩
  · change dist l₀ l₀ < R₁ / 4
    rw [dist_self]; positivity
  · change p1nsLamOp hA δ h0 hmono hD s 0 q.down.1 = _
    rw [p1nsLamOp_zero]
  · obtain ⟨hXl, hX1, hX2, -⟩ := hXp q.down.1 hqG.1
    have hρ1 : (ρb : (Fin 8 → ℝ) → ℝ) (p1nsLamL hA δ h0 hmono hD s q.down.1) = 1 :=
      ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (le_of_lt hqG.2))
    exact congrArg Subtype.val (p1ns_F_eq_xi s h hS h1 hN hr' hrR' h₂ GB hρ hρs
      (p1nsMg_pos As hr') le_rfl hq hXl hX1 hX2 hρ1)

end Amb

/-! ## 3. The assembly over the overlap -/

/-- `B(∂̄ G)` is anti-linear along `(id, e₂)` when `NA (B(∂̄ G))` is anti-linear along the
identity. -/
lemma p1bv_secForm_anti {a : ℂ} {s : Fin 3} {η : Section E2 twoSpheres} {N : HolAutS2}
    {ξ : Section E2 sphere3} (H : P1Bu1Base a s η N ξ)
    (h : IsAntiOff jStd sphere3 ncMU (p1bu1NA H (p1bvF H.ha η H.hU))) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (p1bvF H.ha η H.hU : Form E2 sphTree2.X) := by
  have h1 := p1bvNB_anti (π := (⟨fun _ => a, fun _ => N⟩ : P1BvPar 0)) (l := 0) H h
  have hB : p1bu1NB H (p1bu1NA H (p1bvF H.ha η H.hU)) = p1bvF H.ha η H.hU := by
    rw [p1bu1_NBA, ← P1Bu1Tr.BH _ H.ha]
    exact congrArg (p1bu1TrN H.ha η H.hU).B ((p1bu1TrN H.ha η H.hU).HB H.ha _)
  exact (congrArg (fun F : Form E2 twoSpheres =>
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X)) hB).mp h1

section Asm

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos

/-- **`L` represents the fibre map `NA` at `u`**: at the point `x` of the overlap over `u`, `L`
maps the representatives of an anti-linear form `F` along `(id, e₂)` to those of `NA F`. -/
def P1BvKN (s : Fin 3) (j : Fin nN)
    (u : (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0)
    (L : (ΦN).X 0 →L[ℝ] (FS) 0) : Prop :=
  ∀ (x : (p1g2Psi D (.N s j)).O) (hx : x ∈ p1g2V D (.N s j)), x.down.1 = u →
    ∀ (F : Form E2 twoSpheres) (w : (ntFib NF.C) 0),
      IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
      IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
        (F : Form E2 sphTree2.X) w.1 →
      IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos)
        (p1bu1NA (p1bv_base_N s j hx) F) (L w).1

/-- **`M` represents the inverse fibre map `NB` at `u`**: `M` maps the representatives of an
anti-linear form `ϖ` along the identity to those of `NB ϖ`. -/
def P1BvKNi (s : Fin 3) (j : Fin nN)
    (u : (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0)
    (M : (FS) 0 →L[ℝ] (ΦN).X 0) : Prop :=
  ∀ (x : (p1g2Psi D (.N s j)).O) (hx : x ∈ p1g2V D (.N s j)), x.down.1 = u →
    ∀ (ϖ : Form E2 sphere3) (w : (FS) 0), IsAntiOff jStd sphere3 ncMU ϖ →
      IsFormRep (A := D.As) (δ := D.δs) (h0 := D.h0s) (hmono := D.hmonos) ϖ w.1 →
      IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0) (hmono := NF.C.hmono)
        (p1bu1NB (p1bv_base_N s j hx) ϖ : Form E2 sphTree2.X) ((M w : (ntFib NF.C) 0)).1

variable {NF}

/-- **At most one operator represents the fibre map** at a point of the overlap. -/
lemma p1bvKN_unique {s : Fin 3} {j : Fin nN} {x : (p1g2Psi D (.N s j)).O}
    (hx : x ∈ p1g2V D (.N s j)) {L L' : (ΦN).X 0 →L[ℝ] (FS) 0}
    (h : P1BvKN NF s j x.down.1 L) (h' : P1BvKN NF s j x.down.1 L') : L = L' := by
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨F, hF, hr⟩ := p1bz9_ex_form (w : (ntFib NF.C) 0).2
  exact Subtype.ext ((h x hx rfl F w hF hr).unique (h' x hx rfl F w hF hr))

/-- `|a| < a₁` on `N_{s,j}`. -/
lemma p1bv_small_N {s : Fin 3} {j : Fin nN} {y : _} (hy : y ∈ p1gb10O D s j) :
    ‖y.1‖ < ntSpA1 NF.C := by
  have hpa := ((p1gb10_mem_iff NF (D.rN s j) y).1 hy).1.1
  have h : ‖(p1gb10L NF y).1‖ < p1b3A NF.C := hpa
  rw [p1gb9_p1b3A_eq] at h
  exact (norm_le_pi_norm (p1gb10L NF y).1 p1nbJ).trans_lt h

/-- `p1bv_lam` for the charts of `D`. -/
lemma p1bv_lam_N {s : Fin 3} {j : Fin nN} {x : (p1g2Psi D (.N s j)).O}
    (hx : x ∈ p1g2V D (.N s j)) :
    p1nsLamL D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.down.1 ∈ p1nsLamU s (D.cN s j) ∧
      (p1bvPN s (D.cN s j)).a (p1nsLamL D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.down.1) =
        x.down.1.1 ∧
      (p1bvPN s (D.cN s j)).N (p1nsLamL D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.down.1) =
        p1bu1Aut (D.cN s j) (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x).1 :=
  p1bv_lam (hβ := isCutoff_stdCutoff) (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j) D.h1
    (p1g2Sub D (.N s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) hx

/-- `p1bv_exists_amb` for the charts of `D`. -/
lemma p1bv_exists_amb_N {s : Fin 3} {j : Fin nN} {x₀ : (p1g2Psi D (.N s j)).O}
    (hx₀ : x₀ ∈ p1g2V D (.N s j)) :
    ∃ G : Set ((parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0), IsOpen G ∧
      x₀.down.1 ∈ G ∧
      ∃ m : (parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN)) 0 →
          (p1buCX D.As 8 D.δs D.h0s D.hmonos) 0,
        IsScSmooth (E := parDom ℂ (p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN))
          (F := p1buCX D.As 8 D.δs D.h0s D.hmonos) G m ∧
        ∀ x : (p1g2Psi D (.N s j)).O, x ∈ p1g2V D (.N s j) → x.down.1 ∈ G →
          ((m x.down.1).1 : Fin 8 → ℝ) =
            p1nsLamL D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN s x.down.1 ∧
          (m x.down.1).2 = (p1ssXi D.hAs D.δs D.h0s D.hmonos
            (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x)).1.1 :=
  p1bv_exists_amb (hβ := isCutoff_stdCutoff)
    (haut := p1g2_haut D) s (D.hRN s j) (D.hSN s j) D.h1 (p1g2Sub D (.N s j)) D.rSm_pos D.rSm_le
    (p1g2Sub D .sm) hx₀

variable (NF) in
/-- **The ambient fibre maps of `N_{s,j}`** over its overlap with the smooth chart, representing
the fibre map `NA`, and its inverse `NB`, at every point. -/
theorem p1bv_exists_HN (s : Fin 3) (j : Fin nN) :
    ∃ H : P1Bt5Amb (p1gb10O D s j) (ΦN) (FS) (p1g2V D (.N s j)),
      ∀ x ∈ p1g2V D (.N s j), P1BvKN NF s j x.down.1 (H.A x.down.1) ∧
        P1BvKNi NF s j x.down.1 (H.B x.down.1) := by
  have hSo : IsOpen (p1g2V D (.N s j)) := (p1g2_chartTo_N D s j).choose_spec.isOpen
  refine Exists.elim (p1bu1_exists_amb (Φ := ΦN) (F := FS) (p1n_isScRetract D.hA D.CT.δ
    D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0 isCutoff_stdCutoff (D.rN s j)) hSo
    (fun u L => P1BvKN NF s j u L ∧ ∃ M : (FS) 0 →L[ℝ] (ΦN).X 0, P1BvKNi NF s j u M ∧
      ∀ ζ, (ΦN).P u.1 0 ζ = ζ → M (L ζ) = ζ)
    (fun x hx L L' h h' => p1bvKN_unique hx h.1 h'.1) fun x₀ hx₀ => ?_) fun H hH => ?_
  rotate_left
  · refine ⟨H, fun x hx => ⟨(hH x hx).1, ?_⟩⟩
    obtain ⟨-, M, hM, hML⟩ := hH x hx
    have e : H.B x.down.1 = M := ContinuousLinearMap.ext fun w => by
      have h := hML (H.B x.down.1 w) (H.hBK x.down.1 x.down.2 w)
      rw [H.hAB x hx w] at h
      exact h.symm
    rw [e]; exact hM
  obtain ⟨G, hGo, hx₀G, m, hm, hmq⟩ := p1bv_exists_amb_N hx₀
  obtain ⟨m1, m2⟩ := hmq x₀ hx₀ hx₀G
  obtain ⟨k1, k2, k3⟩ := p1bv_lam_N hx₀
  have hspec := fun x : (p1g2Psi D (.N s j)).O => p1H0Sec_spec D.hAs D.δs D.h0s D.hmonos
    (p1ssXi D.hAs D.δs D.h0s D.hmonos (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x)).1
  have H₀ := p1bv_base_N s j hx₀
  rw [← k2, ← k3] at H₀
  have ha₀ : x₀.down.1.1 ≠ 0 := (p1bv_base_N s j hx₀).ha.1
  obtain ⟨G', hG'o, hxG', hG'G, Dl, hDl⟩ := p1bv_local NF.C D.hAs D.δs D.h0s D.hmonos
    (p1bvPN s (D.cN s j)) s D.GS NF.hs0 hGo hx₀G hm (hspec x₀).1
    (by rw [m2]; exact (hspec x₀).2)
    (by
      rw [m1]
      intro h
      apply ha₀
      rw [← k2, h]
      change (p1nsEnc.symm 0).1 = 0
      rw [map_zero]; rfl)
    (by
      rw [m1]
      filter_upwards [(isOpen_p1nsLamU s (D.cN s j)).mem_nhds k1] with l hl
      exact p1bvPN_smAt hl)
    (by rw [m1]; exact k2) (by rw [m1]; exact H₀)
    (fun i p hp => by
      have hsm := s2_small_of_norm_lt jStd (hspec x₀).1 (hspec x₀).2
        ((p1ss_xi_lt (p1nstTau (p1g2Psi D (.N s j)) (p1g2Psi D .sm) x₀)).trans_le (p1bv_rSm_le D))
        i p (closedDisc_sub_KP hp)
      exact s2BlkEps_spec jStd D.As i p (closedDisc_sub_KP hp) _
        (hsm.trans (by linarith [s2BlkEps_pos jStd D.As])))
  refine ⟨G', hG'o, hxG', Dl, fun y hy hyG => ?_⟩
  obtain ⟨n1, n2⟩ := hmq y hy (hG'G hyG)
  obtain ⟨-, e2, e3⟩ := p1bv_lam_N hy
  have hall := hDl y.down.1 hyG _ _ _ (by rw [n1]; exact e2) (by rw [n1]; exact e3)
    (p1bv_small_N (NF := NF) y.down.2) (hspec y).1 (by rw [n2]; exact (hspec y).2)
    (p1bv_base_N s j hy)
  refine ⟨⟨fun x hx hxy F w hF hw => ?_, Dl.B y.down.1, fun x hx hxy ϖ w hϖ hw => ?_,
    hall.2.2.2.1⟩, hall.2.2⟩
  · obtain rfl : x = y := ULift.ext _ _ (Subtype.ext hxy)
    exact hall.1 F w hF hw
  · obtain rfl : x = y := ULift.ext _ _ (Subtype.ext hxy)
    exact hall.2.1 ϖ w hϖ hw

variable (NF) in
/-- **The ambient fibre maps of `N_{s,j}` carry the section**: for `rN s j ≤ p1bzRadF NF` the
filled section `f′ ∘ L` is carried to the section of the smooth chart. -/
theorem p1bv_HN_sec (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
    (s : Fin 3) (j : Fin nN) (hrN : D.rN s j ≤ p1bzRadF NF)
    {x : (p1gbΨ D In h322 (.N s j)).O} (hx : x ∈ p1g2V D (.N s j))
    {L : (ΦN).X 0 →L[ℝ] (FS) 0} (hL : P1BvKN NF s j x.down.1 L) :
    L (p1gb10G NF x.down.1) = ((p1gbGsm D In h322 (p1bt3Tau (.N s j) x)).1).down := by
  have H := p1bv_base_N s j hx
  have hG := p1bv_glued_mdiff_N NF s j hrN x.down.2 H.ha
  have hF := p1bvF_sec H.ha (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2) H.hU hG
  have hr := p1bv_isFormRep_N NF s j hrN x.down.2 H.ha
  have hsm := p1bv_isFormRep_sm In h322 (p1bt3Tau (.N s j) x)
  have e := p1bu1NA_sec H hG hF
  have ha' : IsAntiOff jStd sphere3 ncMU (p1bu1NA H
      (p1bvF H.ha (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2) H.hU)) := by
    rw [e]
    refine s2Fu_isAntiOff_of_small jStd D.As _ fun i p hp => ?_
    have hsp := p1H0Sec_spec D.hAs D.δs D.h0s D.hmonos
      (p1ssXi D.hAs D.δs D.h0s D.hmonos (p1bt3Tau (In := In) (h322 := h322) (.N s j) x)).1
    exact (s2_small_of_norm_lt jStd hsp.1 hsp.2
      ((p1ss_xi_lt (p1bt3Tau (In := In) (h322 := h322) (.N s j) x)).trans_le
        (p1bv_rSm_le D)) i p hp).trans (by linarith [s2BlkEps_pos jStd D.As])
  have hanti := p1bv_secForm_anti H ha'
  have h := hL x hx rfl _ _ hanti hr
  rw [e] at h
  exact Subtype.ext (h.unique hsm)

end Asm

end GWMemoir
