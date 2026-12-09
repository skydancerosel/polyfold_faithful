import GWMemoir.Torus4GlobN4
import GWMemoir.Torus4GlobR4e

/-!
# The chart map of `12 | 34` into the smooth chart from the two family statements

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Lemma 3.17,
pp. 72–74) with Theorem 2.55 (p. 56), for the family of `GWMemoir.Torus4Glob`.

* **`t4n_nodeSmScLoc`**: `T4gNodeSmScLoc` from `T4nFwdFam` and `T4nInvFam`.  Near `p₀ = (a₀, v₀)`,
  `a₀ ≠ 0`, the map `τ(p) = (λ(a), [ξ_p])` is sc-smooth through the forward family
  (`t4n_tau_isScSmoothOn`), and its inverse is `(κ, [w]) ↦ (μ(κ), π Γ(w̃ - φ_q(q)))`, `μ` a local
  inverse of `λ` (`t4n_lam_localInv`) and `w̃` the lift of `[w]` near `ξ_{p₀}` given by the
  descent of `E₀ → E₀ / Λ'` (`t4nH_isScSmoothOn`); the two compositions are the identity by
  `t4n_pi_xi` and `t4n_xi_pi`.
* **`t4n_nodeSmSc`**: `T4gNodeSmSc` (`t4g_nodeSmSc_of_loc`).
* **`memoir_polyfold_structure_torus4_glob_n`**: `memoir_polyfold_structure_torus4_glob_r'` with the
  nodal-to-smooth chart maps of `12 | 34` reduced to the two family statements.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Loc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L} {j : Fin N}

local notation "OQ" => t4gOQ L hsq (c j)
local notation "E₀" => secSc As δs h0s hmonos
local notation "TO" => Torus4O torus4ΛStd L As δs h0s hmonos
local notation "TP" => torus4Poly torus4ΛStd L As δs h0s hmonos
local notation "ΛP" => torus4ΛPoly torus4ΛStd
local notation "EP" => torusEPoly As δs h0s hmonos
set_option quotPrecheck false in
local notation "PQ" => saQPoly (c j).q (torus4NodeJ J₀ hsq) (c j).hsm (c j).G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
  (c j).hG Neck.isCutoff_stdCutoff
local notation "τ" => t4gTau L hsq As δs h0s hmonos c j

/-- **The local form of `T4gNodeSmSc` from the two family statements.** -/
theorem t4n_nodeSmScLoc (hF : T4nFwdFam L As δs h0s hmonos c j)
    (hI : T4nInvFam L As δs h0s hmonos c j) : T4gNodeSmScLoc L hsq As δs h0s hmonos c j := by
  refine ⟨t4mXi L hsq As δs h0s hmonos c j, t4m_lift L hsq As δs h0s hmonos c j,
    fun p₀ hp₀ => ?_⟩
  set ξ := t4mXi L hsq As δs h0s hmonos c j with hξdef
  have ha₀0 : p₀.down.1.1 ≠ 0 := hp₀
  have ha₀A : ‖p₀.down.1.1‖ < saA1 (c j).hG := p₀.down.2.1.1
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁, F, hFs, hFrep⟩ := hF _ ha₀0 ha₀A
  obtain ⟨B₂, hB₂o, ha₀B₂, hB₂, Rf, hΓ, hrep⟩ := hI _ ha₀0 ha₀A
  obtain ⟨S, T, μ, hSo, hTo, ha₀S, hS, hlamST, -, hmulam, hlammu, hμ⟩ :=
    t4n_lam_localInv ha₀0 (saA1_half (c j).hG ha₀A)
  set S' := S ∩ B₁ ∩ B₂ with hS'def
  have hS'o : IsOpen S' := (hSo.inter hB₁o).inter hB₂o
  set T' := T ∩ μ ⁻¹' S' with hT'def
  have hT'o : IsOpen T' := hμ.continuousOn.isOpen_inter_preimage hTo hS'o
  have hμT' : MapsTo μ T' B₂ := fun κ hκ => hκ.2.2
  -- the descent chart at `[ξ_{p₀}]`
  obtain ⟨U, Vq, inv, hξ₀U, hdf⟩ := MPolyfold.isLocalScDiffeo_descend
    (torusP_isDescentMap L As δs h0s hmonos)
    (ULift.up ⟨ξ p₀.down, trivial⟩ : TorusE As δs h0s hmonos)
  have hVqo : IsOpen Vq := hdf.isScSmoothOn_inv.isOpen
  have hUo : IsOpen U := hdf.isScSmoothOn.isOpen
  -- the inverse
  obtain ⟨hHo, hH⟩ := t4nH_isScSmoothOn (hsq := hsq) hT'o (hμ.mono inter_subset_left) hμT'
    hB₂o hB₂ hΓ hrep
  set g : TO → ULift.{1} OQ := fun y => t4nH J₀ hsq c j μ Rf (y.1, inv y.2) with hgdef
  set V' : Set TO := {y | y.2 ∈ Vq ∧ (y.1, inv y.2) ∈ t4nHDom J₀ hsq c j T' μ Rf} with hV'def
  have hpairc : ContinuousOn (fun y : TO => (y.1, inv y.2)) {y : TO | y.2 ∈ Vq} :=
    continuous_fst.continuousOn.prodMk
      (hdf.isScSmoothOn_inv.continuousOn.comp continuous_snd.continuousOn fun y hy => hy)
  have hV'o : IsOpen V' := hpairc.isOpen_inter_preimage (hVqo.preimage continuous_snd) hHo
  have hfst : (TP).IsScSmoothOn (ΛP) Prod.fst V' :=
    (MPolyfold.isScSmoothMap_fst _ _).mono hV'o (subset_univ _)
  have hsnd : (TP).IsScSmoothOn (torusPoly L As δs h0s hmonos) Prod.snd V' :=
    (MPolyfold.isScSmoothMap_snd _ _).mono hV'o (subset_univ _)
  have hinv : (TP).IsScSmoothOn (EP) (fun y : TO => inv y.2) V' :=
    hdf.isScSmoothOn_inv.comp hsnd fun y hy => hy.1
  have hg : (TP).IsScSmoothOn (PQ) g V' :=
    hH.comp (MPolyfold.IsScSmoothOn.prodMk hfst hinv) fun y hy => hy.2
  -- the forward map
  set xiE : ULift.{1} OQ → TorusE As δs h0s hmonos := fun p => ULift.up ⟨ξ p.down, trivial⟩
    with hxiE
  have hxi := t4n_xi_isScSmoothOn (hsq := hsq) hB₁o hB₁ hFs hFrep
  have htau := t4n_tau_isScSmoothOn (hsq := hsq) hB₁o hB₁ hFs hFrep
  set W1 : Set (ULift.{1} OQ) := {p | p.down.1.1 ∈ S'} with hW1def
  have hW1o : IsOpen W1 :=
    hS'o.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))
  have hW1B : W1 ⊆ {p | p.down.1.1 ∈ B₁} := fun p hp => hp.1.2
  set W := W1 ∩ xiE ⁻¹' U with hWdef
  have hWo : IsOpen W := (hxi.continuousOn.mono hW1B).isOpen_inter_preimage hW1o hUo
  -- the identities
  have hτ : ∀ p ∈ W, τ ξ p = (t4nLamΛ p.down.1.1, torusP L As δs h0s hmonos (xiE p)) :=
    fun p hp => t4n_tau_of_ne _ p (hS _ hp.1.1.1).1
  have hinvξ : ∀ p ∈ W, inv (torusP L As δs h0s hmonos (xiE p)) = xiE p := fun p hp =>
    hdf.left_inv _ hp.2
  have hlamval : ∀ p ∈ W, (t4nLamΛ p.down.1.1 : ℂ) = t4γLam p.down.1.1 := fun p hp =>
    t4nLamΛ_val (mem_t4nLamU (hS _ hp.1.1.1).1 (hS _ hp.1.1.1).2)
  have hamb : ∀ p ∈ W, t4nAmb J₀ hsq c j μ Rf (t4γLam p.down.1.1, ξ p.down) = p.down.1 :=
    fun p hp => by
      have hμa : μ (t4γLam p.down.1.1) = p.down.1.1 := hmulam _ hp.1.1.1
      change (μ (t4γLam p.down.1.1), t4nPi J₀ hsq c j Rf (μ (t4γLam p.down.1.1)) 0
        (ξ p.down - cstSc0 δs h0s hmonos (nodeQ_c (c j).q))) = p.down.1
      rw [hμa, t4n_pi_xi hB₂ hrep p.down hp.1.2]
  have hdom : ∀ p ∈ W, (t4nLamΛ p.down.1.1, xiE p) ∈ t4nHDom J₀ hsq c j T' μ Rf :=
    fun p hp => by
      refine ⟨?_, ?_⟩
      · change (t4nLamΛ p.down.1.1 : ℂ) ∈ T'
        rw [hlamval p hp]
        refine ⟨hlamST hp.1.1.1, ?_⟩
        change μ (t4γLam p.down.1.1) ∈ S'
        rw [hmulam _ hp.1.1.1]
        exact hp.1
      · change ‖(t4nAmb J₀ hsq c j μ Rf ((t4nLamΛ p.down.1.1 : ℂ), ξ p.down)).2‖ < _
        rw [hlamval p hp, hamb p hp]
        exact p.down.2.2
  have hleft : ∀ p ∈ W, g (τ ξ p) = p := fun p hp => by
    rw [hτ p hp]
    change t4nH J₀ hsq c j μ Rf (t4nLamΛ p.down.1.1, inv (torusP L As δs h0s hmonos (xiE p))) = p
    rw [hinvξ p hp]
    refine ULift.ext _ _ (Subtype.ext ?_)
    rw [t4nH_val (t4nHDom_mem hμT' hB₂ hrep (hdom p hp))]
    change t4nAmb J₀ hsq c j μ Rf ((t4nLamΛ p.down.1.1 : ℂ), ξ p.down) = p.down.1
    rw [hlamval p hp, hamb p hp]
  have hright : ∀ y ∈ V', τ ξ (g y) = y := fun y hy => by
    obtain ⟨κ, z⟩ := y
    have hmem := t4nHDom_mem hμT' hB₂ hrep hy.2
    have hgv : (g (κ, z)).down.1 = t4nAmb J₀ hsq c j μ Rf ((κ : ℂ), (inv z).down.1) :=
      t4nH_val hmem
    have hκT : (κ : ℂ) ∈ T' := hy.2.1
    have ha : (g (κ, z)).down.1.1 = μ κ := by rw [hgv]; rfl
    have hμS := hS _ hκT.2.1.1
    have ha0 : (g (κ, z)).down.1.1 ≠ 0 := by rw [ha]; exact hμS.1
    rw [t4n_tau_of_ne _ _ ha0]
    have hξ : ξ (g (κ, z)).down = (inv z).down.1 :=
      t4n_xi_pi hB₂ hrep (hμT' hκT) _ _ hgv
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (t4nLamΛ (g (κ, z)).down.1.1 : ℂ) = κ
      rw [ha, t4nLamΛ_val (mem_t4nLamU hμS.1 hμS.2), hlammu _ hκT.1]
    · change ULift.up (QuotientAddGroup.mk (ξ (g (κ, z)).down)) = z
      rw [hξ]
      exact hdf.right_inv z hy.1
  -- the image
  have himg : τ ξ '' W = V' ∩ g ⁻¹' W := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hτ p hp]
        exact hdf.mapsTo hp.2
      · rw [hτ p hp]
        dsimp only
        rw [hinvξ p hp]
        exact hdom p hp
      · change g (τ ξ p) ∈ W
        rw [hleft p hp]
        exact hp
    · rintro ⟨hy, hgy⟩
      exact ⟨g y, hgy, hright y hy⟩
  have himo : IsOpen (τ ξ '' W) := by
    rw [himg]
    exact hg.continuousOn.isOpen_inter_preimage hV'o hWo
  refine ⟨W, g, ⟨⟨⟨ha₀S, ha₀B₁⟩, ha₀B₂⟩, hξ₀U⟩, fun p hp => (hS _ hp.1.1.1).1, ?_⟩
  exact
    { isScSmoothOn := htau.mono hWo fun p hp => hp.1.1.2
      isScSmoothOn_inv := hg.mono himo (by rw [himg]; exact inter_subset_left)
      mapsTo := mapsTo_image _ _
      mapsTo_inv := by
        rintro _ ⟨p, hp, rfl⟩
        rw [hleft p hp]
        exact hp
      left_inv := hleft
      right_inv := by
        rintro _ ⟨p, hp, rfl⟩
        rw [hleft p hp] }

end Loc

/-! ## The polyfold structure -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

variable {L hsq hskew As δs h0s hmonos c}

include hskew in
/-- **`T4gNodeSmSc` from the two family statements.** -/
theorem t4n_nodeSmSc {j : Fin N} (hF : T4nFwdFam L As δs h0s hmonos c j)
    (hI : T4nInvFam L As δs h0s hmonos c j) : T4gNodeSmSc L hsq As δs h0s hmonos c j :=
  t4g_nodeSmSc_of_loc hskew (t4n_nodeSmScLoc hF hI)

variable (hskew) in
/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`** (memoir Theorem 1.6 through
`memoir_polyfold_structure`), as `memoir_polyfold_structure_torus4_glob_r'` with the hypothesis
`T4gNodeSmScLoc` replaced by the two family statements `T4nFwdFam`, `T4nInvFam`
(`t4n_nodeSmScLoc`). -/
theorem memoir_polyfold_structure_torus4_glob_n
    (HF : ∀ j, T4nFwdFam L As δs h0s hmonos c j) (HI : ∀ j, T4nInvFam L As δs h0s hmonos c j)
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
  memoir_polyfold_structure_torus4_glob_r' hskew (fun j => t4n_nodeSmScLoc (HF j) (HI j)) HS P

end Chart

end GWMemoir
