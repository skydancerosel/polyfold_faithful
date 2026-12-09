import GWMemoir.Torus4GlobR2
import GWMemoir.ScSmoothHatAllFam

/-!
# The relabellings of the smooth chart for families of diffeomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (p. 30),
§2.6 (Theorem 2.55, p. 56) and §3.3, for the relabellings of `GWMemoir.Torus4GlobS2`.

For `14 | 23` the Möbius map `M_{2, κ}` depends on `κ`.  For a family `N_κ` of diffeomorphisms of
`S²`, `κ ∈ Λ₀ = ℂ \ {0, 1}`, the map `(κ, [ξ]) ↦ (m(κ), [ξ ∘ N_κ])` of `Λ₀ × E₀ / Λ'` is
sc-smooth as soon as `(κ, ξ) ↦ ξ ∘ N_κ` is sc-smooth near every `κ₀` on `ℂ ⊕ E₀`
(`T4rFamSc`): the quotient map `E₀ → E₀ / Λ'` is a local sc-diffeomorphism, and on the product
`Λ₀ × E₀` the map reads `(c, w) ↦ w ∘ N_c` in the product chart.

* `t4rFam N`: `(κ, ξ) ↦ ξ ∘ N_κ` on `ℂ ⊕ E₀` (the sc-isomorphisms `t4rI`), `T4rFamSc N`: it is
  sc-smooth on `B ⊕ E₀` for a neighbourhood `B ⊆ Λ₀` of every `κ₀`.
* `t4rG N`: `(κ, a) ↦ a ∘ N_κ` on `Λ₀ × E₀`; **`t4rG_isScSmoothOn`**.
* `t4rMu m N`: `(κ, [ξ]) ↦ (m κ, [ξ ∘ N_κ])`; **`t4rMu_isScSmoothMap`**.
* **`t4gSmRel_of_family`**: `T4gSmRel s` from a family `N_κ = M_{s, κ}⁻¹`, a diffeomorphism `m_s`
  of `Λ₀` and `T4rFamSc` for `N` and for the inverse family `κ' ↦ M_{s, m_s⁻¹ κ'}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The family on `ℂ ⊕ E₀` -/

section Fam

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "E₀" => secSc As δs h0s hmonos

open Classical in
/-- **`(κ, ξ) ↦ ξ ∘ N_κ` on `ℂ ⊕ E₀`** (the sc-isomorphisms `t4rI`), `0` for `κ ∉ Λ₀`. -/
def t4rFam (N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (p : ((ScBanach.const ℂ).prod (E₀)) 0) : (E₀) 0 :=
  if h : p.1 ∈ torus4ΛStd then t4rI As δs h0s hmonos (N ⟨p.1, h⟩) 0 p.2 else 0

/-- **The reparametrization by the family `N` is sc-smooth near every `κ₀ ∈ Λ₀`**: on `B ⊕ E₀`
for an open `B ∋ κ₀` in `Λ₀`. -/
def T4rFamSc (N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) : Prop :=
  ∀ κ₀ : torus4ΛStd, ∃ B : Set ℂ, IsOpen B ∧ (κ₀ : ℂ) ∈ B ∧ B ⊆ (torus4ΛStd : Set ℂ) ∧
    IsScSmooth (famDom (E₀) B) (t4rFam As δs h0s hmonos N)

end Fam

/-! ## 2. The map on `Λ₀ × E₀` -/

section G

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs}

local notation "E₀" => secSc As δs h0s hmonos
local notation "ΛP" => torus4ΛPoly torus4ΛStd
local notation "EP" => torusEPoly As δs h0s hmonos

instance t4r_paracompact_ΛE : ParacompactSpace (torus4ΛStd × TorusE As δs h0s hmonos) :=
  MPolyfold.paracompactSpace_prod (ΛP) (EP)

/-- `(κ, a) ↦ a ∘ N_κ` on `Λ₀ × E₀`. -/
def t4rG (N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (p : torus4ΛStd × TorusE As δs h0s hmonos) : TorusE As δs h0s hmonos :=
  ULift.up ⟨t4rI As δs h0s hmonos (N p.1) 0 p.2.down.1, trivial⟩

lemma t4r_chart_apply (κ₀ κ : torus4ΛStd) : (chartAt ℂ κ₀).extend 𝓘(ℝ, ℂ) κ = (κ : ℂ) := by
  simp [OpenPartialHomeomorph.extend]
  rfl

/-- **`(κ, a) ↦ a ∘ N_κ` is sc-smooth on `B × E₀`**, from the sc-smoothness of `t4rFam N` on
`B ⊕ E₀`: in the product chart it is `(c, w) ↦ w ∘ N_c`. -/
theorem t4rG_isScSmoothOn (N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    {B : Set ℂ} (hB : IsOpen B) (hsm : IsScSmooth (famDom (E₀) B) (t4rFam As δs h0s hmonos N)) :
    ((ΛP).prod (EP)).IsScSmoothOn (EP) (t4rG N)
      {p : torus4ΛStd × TorusE As δs h0s hmonos | (p.1 : ℂ) ∈ B} := by
  have hval : Continuous fun a : TorusE As δs h0s hmonos => a.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen {p : torus4ΛStd × TorusE As δs h0s hmonos | (p.1 : ℂ) ∈ B} :=
    hB.preimage (continuous_subtype_val.comp continuous_fst)
  have hcont : ContinuousOn (t4rG N)
      {p : torus4ΛStd × TorusE As δs h0s hmonos | (p.1 : ℂ) ∈ B} := by
    have hc0 := (hsm 0).continuousOn_base
    have hind : Topology.IsInducing (fun y : TorusE As δs h0s hmonos => y.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    have hm : MapsTo (fun p : torus4ΛStd × TorusE As δs h0s hmonos =>
        (((p.1 : ℂ), p.2.down.1) : ((ScBanach.const ℂ).prod (E₀)) 0))
        {p | (p.1 : ℂ) ∈ B} (famDom (E₀) B) := fun p hp => hp
    refine (hc0.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hval.comp continuous_snd)).continuousOn hm).congr fun p _ => ?_
    change t4rI As δs h0s hmonos (N p.1) 0 p.2.down.1 =
      t4rFam As δs h0s hmonos N ((p.1 : ℂ), p.2.down.1)
    rw [t4rFam, dif_pos p.1.2]
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun x hx => ?_
  set φ₁ := manifoldChart 𝓘(ℝ, ℂ) (Homeomorph.refl torus4ΛStd) (chartAt ℂ x.1)
  set φ₂ := saURetractChart (isScRetract_univ (E₀)) ⟨0, trivial⟩
  set φ := φ₁.prod φ₂
  set V : Set (torus4ΛStd × TorusE As δs h0s hmonos) :=
    {p | (p.1 : ℂ) ∈ B} ∩ φ.source
  have hVo : IsOpen V := hUo.inter φ.isOpen_source
  have hVφ : V ⊆ φ.source := inter_subset_right
  have hφ : ((ΛP).prod (EP)).IsChart φ :=
    (isChart_manifoldChart_chartAt _ x.1).prod ((EP).isChart_of_mem (mem_singleton _))
  have hψ : (EP).IsChart φ₂ := (EP).isChart_of_mem (mem_singleton _)
  refine ⟨φ, φ₂, V, hφ, hψ, hVo, ⟨hx, mem_chart_source ℂ x.1, trivial⟩, fun p hp => ⟨hp.1, hp.2⟩,
    fun _ _ => trivial, ?_⟩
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
  have himg : φ '' V ⊆ famDom (E₀) B := by
    rintro _ ⟨p, hp, rfl⟩
    change φ₁ p.1 ∈ B
    change (chartAt ℂ x.1).extend 𝓘(ℝ, ℂ) p.1 ∈ B
    rw [t4r_chart_apply]
    exact hp.1
  rw [hC]
  refine (isScSmoothRetractMap_iff_exists hR.isScRetract).2
    ⟨fun _ _ => trivial, ScRetraction.id hR, image_id _, ?_⟩
  refine IsScSmooth.congr hR.isScDomain ?_ (hsm.of_subset hR.isScDomain himg)
  rintro _ ⟨p, hp, rfl⟩
  change t4rFam As δs h0s hmonos N (φ p) = φ₂ (t4rG N (φ.symm (φ p)))
  rw [φ.symm_apply_apply (hVφ hp)]
  change t4rFam As δs h0s hmonos N ((chartAt ℂ x.1).extend 𝓘(ℝ, ℂ) p.1, p.2.down.1) = _
  rw [t4r_chart_apply, t4rFam, dif_pos p.1.2]
  rfl

end G

/-! ## 3. The relabelling `(κ, [ξ]) ↦ (m κ, [ξ ∘ N_κ])` -/

section Mu

variable (L : TorusLattice E)
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

local notation "E₀" => secSc As δs h0s hmonos
local notation "TO" => Torus4O torus4ΛStd L As δs h0s hmonos
local notation "TP" => torus4Poly torus4ΛStd L As δs h0s hmonos

/-- **The relabelling `(κ, [ξ]) ↦ (m κ, [ξ ∘ N_κ])`** of `Λ₀ × E₀ / Λ'`. -/
def t4rMu (m : torus4ΛStd → torus4ΛStd)
    (N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (p : TO) : TO :=
  (m p.1, t4rBar L (t4rI As δs h0s hmonos (N p.1)) (t4rI_cst (N p.1)) p.2)

variable {L As δs h0s hmonos}

lemma t4rMu_mk (m : torus4ΛStd → torus4ΛStd)
    (N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (κ : torus4ΛStd) (x : (E₀) 0) :
    t4rMu L As δs h0s hmonos m N (κ, ULift.up (QuotientAddGroup.mk x)) =
      (m κ, ULift.up (QuotientAddGroup.mk (t4rI As δs h0s hmonos (N κ) 0 x))) := rfl

/-- **The relabelling is sc-smooth** when `m` is sc-smooth and `T4rFamSc N`. -/
theorem t4rMu_isScSmoothMap {m : torus4ΛStd → torus4ΛStd}
    (hm : (torus4ΛPoly torus4ΛStd).IsScSmoothMap (torus4ΛPoly torus4ΛStd) m)
    {N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞}
    (hN : T4rFamSc As δs h0s hmonos N) :
    (TP).IsScSmoothMap (TP) (t4rMu L As δs h0s hmonos m N) := by
  refine MPolyfold.IsScSmoothOn.of_locally isOpen_univ fun p₀ _ => ?_
  obtain ⟨B, hBo, hκB, -, hsm⟩ := hN p₀.1
  obtain ⟨a, ha⟩ := (torusP_isDescentMap L As δs h0s hmonos).surjective p₀.2
  obtain ⟨U, V, inv, haU, hdf⟩ :=
    MPolyfold.isLocalScDiffeo_descend (torusP_isDescentMap L As δs h0s hmonos) a
  set W : Set (TO) := {p | (p.1 : ℂ) ∈ B ∧ p.2 ∈ V} with hW
  have hVo : IsOpen V := hdf.isScSmoothOn_inv.isOpen
  have hWo : IsOpen W :=
    (hBo.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (hVo.preimage continuous_snd)
  have hp₀ : p₀ ∈ W := ⟨hκB, by rw [← ha]; exact hdf.mapsTo haU⟩
  refine ⟨W, hWo, hp₀, subset_univ _, ?_⟩
  -- the pairing `p ↦ (p.1, inv p.2)` into `Λ₀ × E₀`
  have hfst : (TP).IsScSmoothOn (torus4ΛPoly torus4ΛStd) Prod.fst W :=
    (MPolyfold.isScSmoothMap_fst _ _).mono hWo (subset_univ _)
  have hsnd : (TP).IsScSmoothOn (torusPoly L As δs h0s hmonos) Prod.snd W :=
    (MPolyfold.isScSmoothMap_snd _ _).mono hWo (subset_univ _)
  have hinv : (TP).IsScSmoothOn (torusEPoly As δs h0s hmonos) (fun p : TO => inv p.2) W :=
    hdf.isScSmoothOn_inv.comp hsnd fun p hp => hp.2
  have hpair : (TP).IsScSmoothOn ((torus4ΛPoly torus4ΛStd).prod (torusEPoly As δs h0s hmonos))
      (fun p : TO => (p.1, inv p.2)) W := MPolyfold.IsScSmoothOn.prodMk hfst hinv
  have hG := (t4rG_isScSmoothOn N hBo hsm).comp hpair fun p hp => hp.1
  have h2 := MPolyfold.IsScSmoothOn.comp (t4r_isScSmoothMap_torusP L) hG (mapsTo_univ _ _)
  have hm' : (TP).IsScSmoothOn (torus4ΛPoly torus4ΛStd) (fun p : TO => m p.1) W :=
    MPolyfold.IsScSmoothOn.comp hm hfst (mapsTo_univ _ _)
  refine (MPolyfold.IsScSmoothOn.prodMk hm' h2).congr fun p hp => ?_
  obtain ⟨κ, z⟩ := p
  have hz : torusP L As δs h0s hmonos (inv z) = z := hdf.right_inv z hp.2
  change (m κ, torusP L As δs h0s hmonos (t4rG N (κ, inv z))) = (m κ, _)
  conv_rhs => rw [← hz]
  rfl

/-- `ξ ↦ ξ ∘ N` followed by `ξ ↦ ξ ∘ N⁻¹` is the identity on `E₀ / Λ'`. -/
lemma t4rI_symm_comp (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : (E₀) 0) :
    t4rI As δs h0s hmonos N.symm 0 (t4rI As δs h0s hmonos N 0 x) = x := by
  refine torusEta_injective ?_
  rw [t4rI_eta, t4rI_eta]
  funext y
  change torusEta x (N (N.symm y)) = torusEta x y
  rw [N.apply_symm_apply]

lemma t4rI_comp_symm (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (x : (E₀) 0) :
    t4rI As δs h0s hmonos N 0 (t4rI As δs h0s hmonos N.symm 0 x) = x := by
  refine torusEta_injective ?_
  rw [t4rI_eta, t4rI_eta]
  funext y
  change torusEta x (N.symm (N y)) = torusEta x y
  rw [N.symm_apply_apply]

variable (L As δs h0s hmonos) in
/-- **`T4gSmRel s` from a family of diffeomorphisms**: if `N_κ = M_{s, κ}⁻¹`, `m_s` is a
diffeomorphism of `Λ₀` with inverse `m'`, and the reparametrizations by `N` and by the inverse
family `κ' ↦ N_{m' κ'}⁻¹ = M_{s, m' κ'}` are sc-smooth (`T4rFamSc`), then the relabelling of the
smooth chart is the sc-diffeomorphism `(κ, [ξ]) ↦ (m_s κ, [ξ ∘ N_κ])`. -/
theorem t4gSmRel_of_family (s : Fin 3) (N : torus4ΛStd → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hN : ∀ κ y, N κ (t4gMob s κ y) = y) {m' : torus4ΛStd → torus4ΛStd}
    (hm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (t4gMsΛ s)) (hm' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ m')
    (h1 : ∀ κ, m' (t4gMsΛ s κ) = κ) (h2 : ∀ κ, t4gMsΛ s (m' κ) = κ)
    (hF : T4rFamSc As δs h0s hmonos N)
    (hF' : T4rFamSc As δs h0s hmonos fun κ' => (N (m' κ')).symm) :
    T4gSmRel L As δs h0s hmonos s := by
  refine ⟨t4rMu L As δs h0s hmonos (t4gMsΛ s) N,
    t4rMu L As δs h0s hmonos m' fun κ' => (N (m' κ')).symm,
    ⟨t4rMu_isScSmoothMap (t4r_isScSmoothMap_of_contMDiff hm) hF,
      t4rMu_isScSmoothMap (t4r_isScSmoothMap_of_contMDiff hm') hF', mapsTo_univ _ _,
      mapsTo_univ _ _, fun p _ => ?_, fun p _ => ?_⟩, fun κ x =>
      ⟨t4rI As δs h0s hmonos (N κ) 0 x, rfl, fun y => ?_⟩⟩
  · obtain ⟨κ, ⟨z⟩⟩ := p
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [t4rMu_mk, t4rMu_mk, h1]
    rw [t4rI_symm_comp]
  · obtain ⟨κ, ⟨z⟩⟩ := p
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [t4rMu_mk, t4rMu_mk, h2]
    rw [t4rI_comp_symm]
  · rw [t4rI_eta]
    change torusPi L (torusEta x (N κ (t4gMob s κ y))) = _
    rw [hN]

end Mu

/-! ## 4. `14 | 23`: `z ↦ (1 - κ) z / (z - κ)` -/

section Two

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The reparametrizations of `14 | 23` are sc-smooth**: `(κ, ξ) ↦ ξ ∘ M_{2, κ}⁻¹` and
`(κ', ξ) ↦ ξ ∘ M_{2, 1 - κ'}` on `ℂ ⊕ E₀`, near every point of `Λ₀`.  This is the family form
of Memoir Theorem 2.55 for the Möbius maps `M_{2, κ} : z ↦ (1 - κ) z / (z - κ)`. -/
def T4rMob2Sc : Prop :=
  T4rFamSc As δs h0s hmonos (fun κ => (t4gMob2 κ).symm) ∧
    T4rFamSc As δs h0s hmonos (fun κ' => t4gMob2 (t4gMsΛ 2 κ'))

lemma t4r_contMDiff_ms2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (t4gMsΛ 2) :=
  t4r_contMDiff_restrict (Λ₀ := torus4ΛStd) (g := fun κ => 1 - κ)
    (fun _ _ => (contDiffAt_const.sub contDiffAt_id))
    (fun _ hκ => t4gMs_mem 2 hκ)

lemma t4r_ms2_ms2 (κ : torus4ΛStd) : t4gMsΛ 2 (t4gMsΛ 2 κ) = κ :=
  Subtype.ext (sub_sub_cancel 1 (κ : ℂ))

variable (L : TorusLattice E)

/-- **`T4gSmRel 2` from the family form of Theorem 2.55** (`T4rMob2Sc`). -/
theorem t4gSmRel_two (H : T4rMob2Sc As δs h0s hmonos) : T4gSmRel L As δs h0s hmonos 2 :=
  t4gSmRel_of_family L As δs h0s hmonos 2 (fun κ => (t4gMob2 κ).symm)
    (fun κ y => (t4gMob2 κ).symm_apply_apply y) t4r_contMDiff_ms2 t4r_contMDiff_ms2
    t4r_ms2_ms2 t4r_ms2_ms2 H.1 H.2

/-- **The relabellings `s ≠ 0`**: `s = 1` by `t4gSmRel_one`, `s = 2` from `T4rMob2Sc`. -/
theorem t4gSmRel_ne_zero (H : T4rMob2Sc As δs h0s hmonos) :
    ∀ s, s ≠ 0 → T4gSmRel L As δs h0s hmonos s := by
  intro s hs
  fin_cases s
  · exact absurd rfl hs
  · exact t4gSmRel_one L As δs h0s hmonos
  · exact t4gSmRel_two As δs h0s hmonos L H

end Two

/-! ## 5. The polyfold structure with the relabellings discharged -/

section Chart

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

variable {L hsq hskew As δs h0s hmonos c}

/-- `t4g_nodeChartE_all_rel` with the relabelling `s = 1` proved and `s = 2` from `T4rMob2Sc`. -/
theorem t4g_nodeChartE_all_r (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos c j)
    (H2 : T4rMob2Sc As δs h0s hmonos) :
    ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j :=
  t4g_nodeChartE_all_rel H0 (t4gSmRel_ne_zero As δs h0s hmonos L H2)

variable (hskew) in
/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), as `memoir_polyfold_structure_torus4_glob_rel` with the relabelling
`s = 1` proved (`t4gSmRel_one`) and `s = 2` reduced to the family form `T4rMob2Sc` of
Theorem 2.55. -/
theorem memoir_polyfold_structure_torus4_glob_r
    (H0 : ∀ j, T4gNodeSmScLoc L hsq As δs h0s hmonos c j)
    (H2 : T4rMob2Sc As δs h0s hmonos)
    (HS : ∀ s j j', j ≠ j' → T4gSameZero L hsq hskew As δs h0s hmonos c s j j')
    (P : ∀ s j, T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j) :
    ∃ H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j,
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos c).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
        (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_rel hskew H0 (t4gSmRel_ne_zero As δs h0s hmonos L H2) HS P

end Chart

end GWMemoir
