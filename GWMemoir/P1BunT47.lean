import GWMemoir.P1BunT46
import GWMemoir.P1CSmTo16
import GWMemoir.P1CSmInv1

/-!
# The parameters and the base data of the corner charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 (pp. 72–74) and
§4 (pp. 101–121): over the overlap of a corner chart `C` with the smooth chart `Ψ_sm`, a point
`q = ((a₁, a₂), x)` with `τ(q) = (p, ξ)` satisfies
`M_p⁻¹ M_κ (⊕_{a₁} exp(η'))(Θ_C(a₁, a₂)(y)) = ex_id(ξ)(y)`, where `η' = p1bvcEta a₂ η_x` is the
section on two spheres obtained by gluing at the second node (`GWMemoir.P1BunT46`).

* `p1bvThC τ a₁ a₂`: `Θ_C(a₁, a₂) = S_{a₁} ∘ M_{W(a₂)}` as a diffeomorphism; `p1bvThC_holo`;
* `p1bvPC κ τ`: the parameters `(a₁, Θ_C, N)` on `ℝ¹⁰ ∋ (a₁, a₂, w)`; **`p1bvPC_smAt`**;
* **`p1bvC_base`**: the base data `P1BvtBase` on the overlap; `p1bvC_lam`: the parameters there;
* **`p1bvC_exists_amb`**: `((a₁, a₂), x) ↦ ((a₁, a₂, w), ξ)` is near every point of the overlap the
  restriction of an sc-smooth map of the ambient space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The normalization -/

/-- `M_{W(a₂)}` as a diffeomorphism. -/
def p1bvWC (τ : Equiv.Perm (Fin 3)) (a₂ : ℂ) : S2D := p1MAutDiffeo (p1MobAut (p1csW τ a₂))

lemma p1bvWC_apply (τ : Equiv.Perm (Fin 3)) (a₂ : ℂ) (y : S2) :
    p1bvWC τ a₂ y = p1csTh τ a₂ y := rfl

/-- **`Θ_C(a₁, a₂) = S_{a₁} ∘ M_{W(a₂)}`** as a diffeomorphism. -/
def p1bvThC (τ : Equiv.Perm (Fin 3)) (a₁ a₂ : ℂ) : S2D := (p1bvWC τ a₂).trans (p1tsS a₁)

lemma p1bvThC_apply (τ : Equiv.Perm (Fin 3)) (a₁ a₂ : ℂ) (y : S2) :
    p1bvThC τ a₁ a₂ y = p1csThm τ a₁ a₂ y := rfl

/-- **`Θ_C(a₁, a₂)` is holomorphic** for `0 < |a₁| < 1/2`. -/
theorem p1bvThC_holo (τ : Equiv.Perm (Fin 3)) {a₁ : ℂ} (ha : a₁ ∈ t4kΛ) (a₂ : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvThC τ a₁ a₂) y).comp (jStdMap y) =
      (jStdMap (p1bvThC τ a₁ a₂ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1bvThC τ a₁ a₂) y) :=
  p1bv_holo_trans (p1bv_holo_aut _) (p1bv_holo_S ha) y

/-- The transports of every section along `u_c` on the chain are invertible. -/
theorem p1bvC_isUnit (η : Section E2 chain3.X) (y : chain3.X.S) : IsUnit (p1byLg η y) :=
  p1bu1_isUnit_NLoc _ _

/-! ## 2. The parameters -/

section Par

/-- **The parameters of the corner chart with centre `κ` and labelling `τ`.** -/
def p1bvPC (κ : p1Conf3) (τ : Equiv.Perm (Fin 3)) : P1BvtPar 10 where
  a L := (p1csEnc.symm L).1.1
  Θ L := p1bvThC τ (p1csEnc.symm L).1.1 (p1csEnc.symm L).1.2
  N L := p1bu1Aut κ (p1csConf κ τ (p1csEnc.symm L).2)

variable {κ : p1Conf3} {τ : Equiv.Perm (Fin 3)}

lemma p1bvPC_conf {L : Fin 10 → ℝ} (h : L ∈ p1csLamU κ τ) (w : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : (Fin 10 → ℝ) × S2 => p1csConf κ τ (p1csEnc.symm q.1).2) (L, w) := by
  have h2 : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1csEnc.symm L).2 :=
    contDiff_snd.comp p1csEnc.symm.contDiff
  have h3 : ContMDiffAt 𝓘(ℝ, Fin 10 → ℝ) p1I3 ∞
      (fun L : Fin 10 → ℝ => p1csConf κ τ (p1csEnc.symm L).2) L :=
    ContMDiffAt.comp (g := p1csConf κ τ) (f := fun L : Fin 10 → ℝ => (p1csEnc.symm L).2) L
      (contMDiffAt_p1csConf κ τ h.2.2) h2.contMDiff.contMDiffAt
  exact ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => p1csConf κ τ (p1csEnc.symm L).2)
    (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, w) h3 contMDiffAt_fst

lemma p1bvPC_sΘ {L : Fin 10 → ℝ} (h : L ∈ p1csLamU κ τ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : (Fin 10 → ℝ) × S2 => (p1bvPC κ τ).Θ q.1 q.2) (L, y) := by
  have ha : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.1 :=
    contDiff_fst.comp (contDiff_fst.comp p1csEnc.symm.contDiff)
  have ha₂ : ContDiff ℝ ∞ fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.2 :=
    contDiff_snd.comp (contDiff_fst.comp p1csEnc.symm.contDiff)
  have hW : ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) p1I3 ∞
      (fun q : (Fin 10 → ℝ) × S2 => p1csW τ (p1csEnc.symm q.1).1.2) (L, y) :=
    ContMDiffAt.comp (g := p1csW τ)
      (f := fun q : (Fin 10 → ℝ) × S2 => (p1csEnc.symm q.1).1.2) (L, y)
      (contMDiffAt_p1csW τ h.2.1)
      (ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.2)
        (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) ha₂.contMDiff.contMDiffAt contMDiffAt_fst)
  have hM := p1bv_cmdAt_mob hW (contMDiffAt_snd (I := 𝓘(ℝ, Fin 10 → ℝ)) (J := 𝓘(ℝ, E2)))
  have hA : ContMDiffAt (𝓘(ℝ, Fin 10 → ℝ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Fin 10 → ℝ) × S2 => (p1csEnc.symm q.1).1.1) (L, y) :=
    ContMDiffAt.comp (g := fun L : Fin 10 → ℝ => (p1csEnc.symm L).1.1)
      (f := fun q : (Fin 10 → ℝ) × S2 => q.1) (L, y) ha.contMDiff.contMDiffAt contMDiffAt_fst
  have hT := ContMDiffAt.comp (g := p1tsSf) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))
    (f := fun q : (Fin 10 → ℝ) × S2 => ((p1csEnc.symm q.1).1.1,
      p1Mob (p1csW τ (p1csEnc.symm q.1).1.2) q.2)) (L, y)
    (contMDiffAt_p1tsSf h.1 _) (hA.prodMk hM)
  refine hT.congr_of_eventuallyEq ?_
  have hc : Continuous fun q : (Fin 10 → ℝ) × S2 => (p1csEnc.symm q.1).1.1 :=
    ha.continuous.comp continuous_fst
  filter_upwards [(isOpen_t4kΛ.preimage hc).mem_nhds h.1] with q hq
  exact p1tsS_eq_f hq _

/-- **The parameters are smooth on `p1csLamU`.** -/
theorem p1bvPC_smAt {L : Fin 10 → ℝ} (h : L ∈ p1csLamU κ τ) : (p1bvPC κ τ).SmAt L where
  ha := h.1
  sΘ := p1bvPC_sΘ h
  sφ w := p1bv_cmdAt_mobInv (p1bvPC_conf h w) (p1bv_cmdAt_mob contMDiffAt_const contMDiffAt_snd)
  sψ w := p1bv_cmdAt_mobInv contMDiffAt_const (p1bv_cmdAt_mob (p1bvPC_conf h w) contMDiffAt_snd)

end Par

/-! ## 3. The overlap -/

section Pair

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {hβ : IsCutoff stdCutoff} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **The base data hold on the overlap**: at `q = ((a₁, a₂), x)` with `τ(q) = (p, ξ)`,
`P1BvtBase a₁ Θ_C(a₁, a₂) (p1bvcEta a₂ η_x) (M_p⁻¹ M_κ) ξ`, for radii of the smooth chart at most
`s2Rad`. -/
theorem p1bvC_base (hrS : r' ≤ s2Rad jStd As) {q : (ΦC).O} (hq : q ∈ p1nstV (ΦC) (Φs)) :
    P1BvtBase q.down.1.1.1 (p1bvThC τ q.down.1.1.1 q.down.1.1.2)
      (p1bvcEta q.down.1.1.2 (ntKEta C q.down.1.2))
      (p1bu1Aut κ (p1nstTau (ΦC) (Φs) q).1)
      (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦC) (Φs) q)).1) := by
  obtain ⟨ha₁, ha₂, -⟩ := p1cst_tau_spec hr' hrR' h₂ hq
  have hΛ₁ : q.down.1.1.1 ∈ t4kΛ := p1cst_mem_t4kΛ₁ q ha₁
  have hΛ₂ : q.down.1.1.2 ∈ t4kΛ := p1cst_mem_t4kΛ₂ q ha₂
  refine ⟨hΛ₁, p1bu1_hU _, fun y => ?_, p1bvThC_holo τ hΛ₁ _, fun y => ?_⟩
  · have hs := p1H0Sec_spec hAs δs h0s hmonos
      (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦC) (Φs) q)).1
    refine p1h_isUnit_transport hAs δs h0s hmonos hs.1 ?_ hs.2 y
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (p1ss_xi_lt (p1nstTau (ΦC) (Φs) q)) hrS
  · have h := (p1cst_tau_iff_gl hr' hrR' h₂ q ha₁ ha₂ _).1 ⟨hq, rfl⟩ y
    have hW : p1cstWq τ (p1cstQ q) ha₁ ha₂ = p1csW τ q.down.1.1.2 := p1cstW_eq_csW τ _ _ _ _
    rw [hW] at h
    have hg := p1bvc_gl (ntKEta C q.down.1.2) hΛ₁ hΛ₂ (p1Mob (p1csW τ q.down.1.1.2) y)
    have hS : p1byS2 q.down.1.1.1 (p1Mob (p1csW τ q.down.1.1.2) y) =
        p1bvThC τ q.down.1.1.1 q.down.1.1.2 y := p1cgSc_eq_S hΛ₁ _
    have hu : p1byU (ntKEta C q.down.1.2) = ntExp ntCentre3 C.L (ntocEta C (p1cstQ q).1.2) := by
      rw [p1byU, hL]; rfl
    rw [p1bu1Aut_φ, ← hS, hg, hu]
    refine (congrArg (fun w => p1MobInv (p1nstTau (ΦC) (Φs) q).1 (p1Mob κ w)) h).trans ?_
    rw [p1Mob_p1MobInv, p1MobInv_p1Mob]
    rfl

/-- The parameters of a point of the overlap: they lie in `p1csLamU`, and `a`, `Θ`, `N` are
`a₁`, `Θ_C(a₁, a₂)`, `M_p⁻¹ M_κ` with `(p, ξ) = τ((a₁, a₂), x)`. -/
lemma p1bvC_lam {q : (ΦC).O} (hq : q ∈ p1nstV (ΦC) (Φs)) :
    p1csLam C τ q.down.1 ∈ p1csLamU κ τ ∧
      (p1bvPC κ τ).a (p1csLam C τ q.down.1) = q.down.1.1.1 ∧
      (p1bvPC κ τ).Θ (p1csLam C τ q.down.1) = p1bvThC τ q.down.1.1.1 q.down.1.1.2 ∧
      (p1bvPC κ τ).N (p1csLam C τ q.down.1) = p1bu1Aut κ (p1nstTau (ΦC) (Φs) q).1 := by
  refine ⟨p1cs_lam_mem hr' hrR' h₂ hq, ?_, ?_, ?_⟩
  · change (p1csEnc.symm _).1.1 = _
    rw [p1csEnc_symm_lam]
  · change p1bvThC τ (p1csEnc.symm _).1.1 (p1csEnc.symm _).1.2 = _
    rw [p1csEnc_symm_lam]
  · change p1bu1Aut κ (p1csConf κ τ (p1csEnc.symm _).2) = _
    rw [p1csEnc_symm_lam]
    exact congrArg (p1bu1Aut κ) (p1cs_conf_tau hr' hrR' h₂ hq)

/-- **`((a₁, a₂), x) ↦ (L, ξ)` is the restriction of an sc-smooth map** of the ambient space, near
every point of the overlap. -/
theorem p1bvC_exists_amb {q₀ : (ΦC).O} (hq₀ : q₀ ∈ p1nstV (ΦC) (Φs)) :
    ∃ G : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0), IsOpen G ∧ q₀.down.1 ∈ G ∧
      ∃ m : (parDom (ℂ × ℂ) (ntEuSc C)) 0 → (p1buCX As 10 δs h0s hmonos) 0,
        IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C)) (F := p1buCX As 10 δs h0s hmonos) G m ∧
        ∀ q ∈ p1nstV (ΦC) (Φs), q.down.1 ∈ G →
          ((m q.down.1).1 : Fin 10 → ℝ) = p1csLam C τ q.down.1 ∧
          (m q.down.1).2 = (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦC) (Φs) q)).1.1 := by
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨hΛ₀, -⟩ := p1cs_Yz_tau hr' hrR' h₂ (κ := κ) hq₀
  obtain ⟨B, hBo, h₀B, -, X, hXs, hXp⟩ :=
    p1cs_exists_inputs C τ As δs h0s hmonos hΛ₀.1 hΛ₀.2
  set l₀ := p1csLam C τ q₀.down.1 with hl₀def
  have hl₀ : l₀ ∈ p1csLamU κ τ := p1cs_lam_mem hr' hrR' h₂ hq₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1csLamU κ τ) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1csLamU κ τ := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  set g := p1csCoefG κ τ As hρb hρs (p1nsMg_pos As hr')
  set DX := famDom (ntEuSc C) B with hDXdef
  have hd := isScDomain_famDom (X := ntEuSc C) hBo
  have hDXo : IsOpen DX := hBo.preimage continuous_fst
  set G : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
    DX ∩ p1csLam C τ ⁻¹' Metric.ball l₀ (R₁ / 4) with hGdef
  have hGo : IsOpen G := hDXo.inter (Metric.isOpen_ball.preimage (p1csLam C τ).continuous)
  have hdG : IsScDomain (parDom (ℂ × ℂ) (ntEuSc C)) G := (relOpen_of_isOpen hGo).isScDomain
  have hFt : IsScSmooth DX (fun x => p1nsF hAs GB δs h0s hmonos g (X x)) :=
    (p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
      (mapsTo_univ _ _)
  have hF2 : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C))
      (F := blocks As δs h0s hmonos) G (fun x => (p1nsF hAs GB δs h0s hmonos g (X x)).1) :=
    ((p1ncbIncl (ncM_sectionsDense δs h0s hmonos As hAs)).isScSmooth (isScDomain_univ _)).comp
      hdG (isScDomain_univ _) (hFt.of_subset hdG inter_subset_left) (mapsTo_univ _ _)
  have hF1 : IsScSmooth (E := parDom (ℂ × ℂ) (ntEuSc C))
      (F := ScBanach.const (Fin 10 → ℝ)) G (p1csLam C τ) :=
    (p1cev_clm_isScSmooth (p1csLam C τ)).of_subset hdG (subset_univ _)
  refine ⟨G, hGo, ⟨h₀B, ?_⟩, _, hF1.scPair hdG hF2, fun q hq hqG => ⟨rfl, ?_⟩⟩
  · rw [mem_preimage, Metric.mem_ball, dist_self]; positivity
  · obtain ⟨hXl, hX1, hX2, hX3⟩ := hXp q.down.1 hqG.1
    have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1csLam C τ q.down.1) = 1 :=
      ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (le_of_lt hqG.2))
    exact congrArg Subtype.val (p1cs_F_eq_xi hr' hrR' h₂ GB hρb hρs
      (p1nsMg_pos As hr') le_rfl hq hXl hX1 hX2 hX3 hρ1)

end Pair

end GWMemoir
