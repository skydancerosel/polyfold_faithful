import GWMemoir.Torus4GlobN3

/-!
# The chart map of `12 | 34` into the smooth chart: the inverse map is sc-smooth

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Lemma 3.17,
pp. 72–74), for the family of `GWMemoir.Torus4Glob`.

With `μ` a `C^∞` local inverse of `λ` on `T` and `Γ` a right inverse of the gluing over `B ⊇ μ(T)`
(`T4nInvRep`), the inverse of `p ↦ (λ(a), ξ_p)` is, in the ambient space `ℂ ⊕ H^{3,δ₀}_c` of `O_q`,

  `(κ, w) ↦ (μ(κ), π_{μ(κ)} Γ(μ(κ))(w - φ_q(q)))`  (`t4nAmb`).

* **`t4nAmb_isScSmooth`**: `t4nAmb` is sc-smooth on `{κ ∈ T} ⊕ E₀`;
* `t4nAmb_mem`: its values lie in `O_q` where `‖π Γ(w - φ_q(q))‖ < r_q/(K+1)`;
* `t4nH`, `t4nHDom`, **`t4nH_isScSmoothOn`**: the map `Λ₀ × E₀ → O_q`, sc-smooth on the open set
  `t4nHDom` (product chart of `Λ₀ × E₀`, retract chart of `O_q`, as in `t4rG_isScSmoothOn`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Amb

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L} {j : Fin N}

local notation "OQ" => t4gOQ L hsq (c j)
local notation "E₀" => secSc As δs h0s hmonos
set_option quotPrecheck false in
local notation "BL" => blocks (c j).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "SE" => secScN (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG
set_option quotPrecheck false in
local notation "CST" => cstSc0 δs h0s hmonos (nodeQ_c (c j).q)
set_option quotPrecheck false in
local notation "QS" => saQCoreSet (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG Neck.isCutoff_stdCutoff
set_option quotPrecheck false in
local notation "PQ" => saQPoly (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG Neck.isCutoff_stdCutoff
local notation "ΛP" => torus4ΛPoly torus4ΛStd
local notation "EP" => torusEPoly As δs h0s hmonos

variable (J₀ hsq c j) in
/-- **The inverse in the ambient space**: `(κ, w) ↦ (μ(κ), π_{μ(κ)} Γ(μ(κ))(w - φ_q(q)))`. -/
def t4nAmb (μ : ℂ → ℂ) (Rf : ℂ → ScOperator (E₀) (BL))
    (p : ((ScBanach.const ℂ).prod (E₀)) 0) : ((ScBanach.const ℂ).prod (SE)) 0 :=
  (μ p.1, t4nPi J₀ hsq c j Rf (μ p.1) 0 (p.2 - CST))

/-- **The inverse is sc-smooth in the ambient space** on `{κ ∈ T} ⊕ E₀`. -/
theorem t4nAmb_isScSmooth {T B : Set ℂ} {μ : ℂ → ℂ} {Rf : ℂ → ScOperator (E₀) (BL)}
    (hTo : IsOpen T) (hμ : ContDiffOn ℝ ∞ μ T) (hμB : MapsTo μ T B) (hBo : IsOpen B)
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hΓ : ∀ n, IsScFam n ℂ (E₀) (BL) B Rf)
    (hrep : T4nInvRep As δs h0s hmonos c j B Rf) :
    IsScSmooth (famDom (E₀) T) (t4nAmb J₀ hsq c j μ Rf) := by
  have hD := isScDomain_famDom (X := E₀) hTo
  have hTd : IsScDomain (ScBanach.const ℂ) T := by
    have := (isScDomain_univ (ScBanach.const ℂ)).inter_isOpen hTo
    rwa [univ_inter] at this
  have hμs : IsScSmooth (E := ScBanach.const ℂ) (F := ScBanach.const ℂ) T μ :=
    (isScSmooth_iff_contDiffOn_const hTd μ).2 hμ
  have h1 : IsScSmooth (F := ScBanach.const ℂ) (famDom (E₀) T)
      (fun p : ((ScBanach.const ℂ).prod (E₀)) 0 => μ p.1) := by
    refine IsScSmooth.congr hD ?_
      (hμs.comp hD hTd ((ScBanach.prodFstOp _ _).isScSmooth hD) fun p hp => hp)
    intro p _; rfl
  have hcs := cstSc0_mem_smooth As δs h0s hmonos (-nodeQ_c (c j).q)
  have h2 : IsScSmooth (famDom (E₀) T)
      (fun p : ((ScBanach.const ℂ).prod (E₀)) 0 => p.2 - CST) := by
    refine IsScSmooth.congr hD (fun p _ => ?_)
      ((isScSmooth_add_const hcs (isScDomain_univ (E₀))).comp hD (isScDomain_univ _)
        ((ScBanach.prodSndOp _ _).isScSmooth hD) (mapsTo_univ _ _))
    change p.2 + cstSc0 δs h0s hmonos (-nodeQ_c (c j).q) = p.2 - CST
    rw [map_neg, sub_eq_add_neg]
  have hP : IsScSmooth (famDom (E₀) B) (famMap (t4nPi J₀ hsq c j Rf)) := fun n =>
    (t4nPi_isScFam hBo hB hΓ hrep n).isSck hBo
  have h3 := hP.comp hD (isScDomain_famDom hBo) (h1.scPair hD h2) fun p hp => hμB hp
  refine IsScSmooth.congr hD ?_ (h1.scPair hD h3)
  intro p _; rfl

/-- **The values of the inverse lie in `O_q`** where the second component is small. -/
lemma t4nAmb_mem {B : Set ℂ} {μ : ℂ → ℂ} {Rf : ℂ → ScOperator (E₀) (BL)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    {p : ((ScBanach.const ℂ).prod (E₀)) 0} (hp : μ p.1 ∈ B)
    (hn : ‖(t4nAmb J₀ hsq c j μ Rf p).2‖ < saQRad (E := E) (c j).q) :
    t4nAmb J₀ hsq c j μ Rf p ∈ QS := by
  obtain ⟨ha0, haA⟩ := hB _ hp
  refine ⟨⟨haA, ?_⟩, hn⟩
  obtain ⟨η, hr, hc, hm, -⟩ := hrep _ hp (p.2 - CST)
  have hK := (t4m_inv_lvl_core Neck.isCutoff_stdCutoff ha0 (c j).hA (c j).h1 (c j).hG haA 0
    (Rf (μ p.1) 0 (p.2 - CST)) η hr hc hm).2.1
  refine (saProj_eq_self_iff_saK _ _ _ _ _ _ _ _ _ _ _ ha0 haA _).2 ?_
  change SaK _ _ _ _ _ _ (t4nPi J₀ hsq c j Rf (μ p.1) 0 (p.2 - CST)).1
  rw [t4n_pi_val hB hrep hp]
  exact hK

variable (J₀ hsq c j) in
open Classical in
/-- **The inverse on `Λ₀ × E₀`**: `(κ, w) ↦ (μ(κ), π Γ(w - φ_q(q)))` where this lies in `O_q`,
the point `0` elsewhere. -/
def t4nH (μ : ℂ → ℂ) (Rf : ℂ → ScOperator (E₀) (BL))
    (y : torus4ΛStd × TorusE As δs h0s hmonos) : ULift.{1} OQ :=
  if h : t4nAmb J₀ hsq c j μ Rf ((y.1 : ℂ), y.2.down.1) ∈ QS then ULift.up ⟨_, h⟩
  else ULift.up (saQCore0 _ _ _ _ _ _ _ _ _ _ _ _)

variable (J₀ hsq c j) in
/-- The open set `{(κ, w) : κ ∈ T, ‖π Γ(w - φ_q(q))‖ < r_q/(K+1)}` where `t4nH` is the inverse. -/
def t4nHDom (T : Set ℂ) (μ : ℂ → ℂ) (Rf : ℂ → ScOperator (E₀) (BL)) :
    Set (torus4ΛStd × TorusE As δs h0s hmonos) :=
  {y | (y.1 : ℂ) ∈ T ∧
    ‖(t4nAmb J₀ hsq c j μ Rf ((y.1 : ℂ), y.2.down.1)).2‖ < saQRad (E := E) (c j).q}

lemma t4nH_val {μ : ℂ → ℂ} {Rf : ℂ → ScOperator (E₀) (BL)}
    {y : torus4ΛStd × TorusE As δs h0s hmonos}
    (hy : t4nAmb J₀ hsq c j μ Rf ((y.1 : ℂ), y.2.down.1) ∈ QS) :
    (t4nH J₀ hsq c j μ Rf y).down.1 = t4nAmb J₀ hsq c j μ Rf ((y.1 : ℂ), y.2.down.1) := by
  unfold t4nH
  rw [dif_pos hy]

lemma t4nHDom_mem {T B : Set ℂ} {μ : ℂ → ℂ} {Rf : ℂ → ScOperator (E₀) (BL)} (hμB : MapsTo μ T B)
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    {y : torus4ΛStd × TorusE As δs h0s hmonos} (hy : y ∈ t4nHDom J₀ hsq c j T μ Rf) :
    t4nAmb J₀ hsq c j μ Rf ((y.1 : ℂ), y.2.down.1) ∈ QS :=
  t4nAmb_mem hB hrep (hμB hy.1) hy.2

/-- **The inverse on `Λ₀ × E₀` is sc-smooth** on `t4nHDom`, an open set. -/
theorem t4nH_isScSmoothOn {T B : Set ℂ} {μ : ℂ → ℂ} {Rf : ℂ → ScOperator (E₀) (BL)}
    (hTo : IsOpen T) (hμ : ContDiffOn ℝ ∞ μ T) (hμB : MapsTo μ T B) (hBo : IsOpen B)
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hΓ : ∀ n, IsScFam n ℂ (E₀) (BL) B Rf)
    (hrep : T4nInvRep As δs h0s hmonos c j B Rf) :
    IsOpen (t4nHDom J₀ hsq c j T μ Rf) ∧
      ((ΛP).prod (EP)).IsScSmoothOn (PQ) (t4nH J₀ hsq c j μ Rf) (t4nHDom J₀ hsq c j T μ Rf) := by
  have hsm := t4nAmb_isScSmooth (hsq := hsq) hTo hμ hμB hBo hB hΓ hrep
  have hval : Continuous fun a : TorusE As δs h0s hmonos => a.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hT' : IsOpen {y : torus4ΛStd × TorusE As δs h0s hmonos | (y.1 : ℂ) ∈ T} :=
    hTo.preimage (continuous_subtype_val.comp continuous_fst)
  have hm : MapsTo (fun y : torus4ΛStd × TorusE As δs h0s hmonos =>
      (((y.1 : ℂ), y.2.down.1) : ((ScBanach.const ℂ).prod (E₀)) 0))
      {y | (y.1 : ℂ) ∈ T} (famDom (E₀) T) := fun y hy => hy
  have hcA : ContinuousOn (fun y : torus4ΛStd × TorusE As δs h0s hmonos =>
      t4nAmb J₀ hsq c j μ Rf ((y.1 : ℂ), y.2.down.1)) {y | (y.1 : ℂ) ∈ T} :=
    (hsm 0).continuousOn_base.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hval.comp continuous_snd)).continuousOn hm
  have hUo : IsOpen (t4nHDom J₀ hsq c j T μ Rf) :=
    hcA.isOpen_inter_preimage hT' (isOpen_lt (continuous_norm.comp continuous_snd)
      continuous_const)
  refine ⟨hUo, ?_⟩
  have hcont : ContinuousOn (t4nH J₀ hsq c j μ Rf) (t4nHDom J₀ hsq c j T μ Rf) := by
    have hind : Topology.IsInducing (fun z : ULift.{1} OQ => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact (hcA.mono fun y hy => hy.1).congr fun y hy =>
      t4nH_val (t4nHDom_mem hμB hB hrep hy)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun x hx => ?_
  set φ₁ := manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl torus4ΛStd) (chartAt ℂ x.1)
  set φ₂ := saURetractChart (isScRetract_univ (E₀)) ⟨0, trivial⟩
  set φ := φ₁.prod φ₂
  set ψ := saURetractChart (saQ_isScRetract (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G
    nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
    nodeWeights_spec.1 (c j).hG Neck.isCutoff_stdCutoff) (saQCore0 _ _ _ _ _ _ _ _ _ _ _ _)
  set V : Set (torus4ΛStd × TorusE As δs h0s hmonos) :=
    t4nHDom J₀ hsq c j T μ Rf ∩ φ.source
  have hVo : IsOpen V := hUo.inter φ.isOpen_source
  have hVφ : V ⊆ φ.source := inter_subset_right
  have hφ : ((ΛP).prod (EP)).IsChart φ :=
    (isChart_manifoldChart_chartAt _ x.1).prod ((EP).isChart_of_mem (mem_singleton _))
  have hψ : (PQ).IsChart ψ := (PQ).isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, V, hφ, hψ, hVo, ⟨hx, mem_chart_source ℂ x.1, trivial⟩, fun p hp => ⟨hp.1, hp.2⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨W, hW, hWeq⟩ := φ.exists_isOpen_image_eq hVφ hVo
  have hO : IsOpen φ.model.O := by
    change IsOpen (φ₁.model.O ×ˢ φ₂.model.O)
    exact ((chartAt ℂ x.1).isOpen_extend_target (I := 𝓘(ℝ, ℂ))).prod isOpen_univ
  have hS : IsOpen (φ '' V) := by rw [hWeq]; exact hO.inter hW
  have hC : φ.model.C = univ := by
    change φ₁.model.C ×ˢ φ₂.model.C = univ
    exact univ_prod_univ
  have hR : IsRelOpenInQuadrant φ.model.E univ (φ '' V) :=
    ⟨isPartialQuadrant_univ _, φ '' V, hS, (inter_univ _).symm⟩
  have himg : φ '' V ⊆ famDom (E₀) T := by
    rintro _ ⟨p, hp, rfl⟩
    change (chartAt ℂ x.1).extend 𝓘(ℝ, ℂ) p.1 ∈ T
    rw [t4r_chart_apply]
    exact hp.1.1
  rw [hC]
  refine (isScSmoothRetractMap_iff_exists hR.isScRetract).2
    ⟨fun _ _ => (t4nH J₀ hsq c j μ Rf _).down.2, ScRetraction.id hR, image_id _, ?_⟩
  refine IsScSmooth.congr hR.isScDomain ?_ (hsm.of_subset hR.isScDomain himg)
  rintro _ ⟨p, hp, rfl⟩
  change t4nAmb J₀ hsq c j μ Rf (φ p) = ψ (t4nH J₀ hsq c j μ Rf (φ.symm (φ p)))
  rw [φ.symm_apply_apply (hVφ hp)]
  change t4nAmb J₀ hsq c j μ Rf ((chartAt ℂ x.1).extend 𝓘(ℝ, ℂ) p.1, p.2.down.1) =
    (t4nH J₀ hsq c j μ Rf p).down.1
  rw [t4r_chart_apply, t4nH_val (t4nHDom_mem hμB hB hrep hp.1)]

end Amb

end GWMemoir
