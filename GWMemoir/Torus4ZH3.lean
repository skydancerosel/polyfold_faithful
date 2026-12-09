import GWMemoir.Torus4ZH2

/-!
# The transitions of one splitting as local strong bundle isomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (Proposition 3.39,
p. 98), for two nodal charts at `q₁`, `q₂` moved from one datum `c₀` (`GWMemoir.Torus4GlobZ1`).

The strong bundle of the nodal chart at `q` is the pull-back `ι*K → O_q` of `K → O` along the
inclusion `ι : O_q → O` (`t4nbData`, `GWMemoir.Torus4NodeB`).  Over the translation
`τ_e : t4zDom e → t4zDom (-e)` the map `k ↦ (τ_e(p k), ξ)`, which is the identity of the blocks
on the fibres, is the composite

  `ι*K ⟶ K ⟶ K ⟶ ι*K`

of the projection of the pull-back (`t4zh_pb_iso`), the translation of `K`
(`t4zh_Tr_locIso`, `GWMemoir.Torus4ZH2`) and the inverse of the projection (`t4zh_pb_inv`).

* **`t4zh_same_iso`**: every map `Θ` over `τ_e` which is the identity of the blocks on the fibres
  is a local strong bundle isomorphism `MBLocIso` from `t4zDom e` onto `t4zDom (-e)`.
* **`t4zh_same`**: `T4zfSame` for the common-atlas family `t4zFam c₀ qs` and the identity of the
  blocks `t4zfT` (`GWMemoir.Torus4ZF2`), with no hypotheses.
* **`memoir_theorem_1_12_torus4_zh`**: `memoir_theorem_1_12_torus4_zf` without `T4zfSame`.  What
  stays open is `T4zFibCharts … (t4zfT …)`, the fibre charts over `a ≠ 0` (memoir Lemma 3.17
  with Theorem 2.55 for the fibres).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The pulled-back strong bundles -/

section Same

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- `ι : O_q → O` is sc-smooth. -/
abbrev t4zhHι (c : T4gNode L) :=
  t4nbι_isScSmoothMap c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- **The strong bundle `ι*K → O_q`** of the nodal chart with data `c`. -/
abbrev t4zhPB (c : T4gNode L) := (t4zhB L hsq c).pullback (t4zhHι L hsq c)

variable (c₀ : T4gNode L) (q₁ q₂ : TorusQ L) (e : E)

/-- The composite `ι*K ⟶ K ⟶ K ⟶ ι*K`, with the junk value `k₀`. -/
def t4zhΘ (k₀ : pullbackSpace (t4zhP L hsq (c₀.t4zMove L q₂)) (t4zhι L hsq (c₀.t4zMove L q₂))) :
    pullbackSpace (t4zhP L hsq (c₀.t4zMove L q₁)) (t4zhι L hsq (c₀.t4zMove L q₁)) →
      pullbackSpace (t4zhP L hsq (c₀.t4zMove L q₂)) (t4zhι L hsq (c₀.t4zMove L q₂)) :=
  t4zhPbInv (t4zhS L hsq (c₀.t4zMove L q₂)) (t4zhU L hsq c₀ q₂ q₁ (-e))
      (t4zh_ιV_diffeo L hsq c₀ q₂ q₁ (-e)).right_inv k₀ ∘
    (t4zhTr L hsq c₀ q₁ q₂ e ∘
      pullbackProj' (t4zhP L hsq (c₀.t4zMove L q₁)) (t4zhι L hsq (c₀.t4zMove L q₁)))

/-- **The composite is a local strong bundle isomorphism** over `σ ∘ g ∘ ι`. -/
theorem t4zh_Θ_locIso
    (k₀ : pullbackSpace (t4zhP L hsq (c₀.t4zMove L q₂)) (t4zhι L hsq (c₀.t4zMove L q₂))) :
    MBLocIso (t4zhPB L hsq (c₀.t4zMove L q₁)) (t4zhPB L hsq (c₀.t4zMove L q₂))
      (t4zhS L hsq (c₀.t4zMove L q₂) ∘ (t4zhG L hsq c₀ q₁ q₂ e ∘ t4zhι L hsq (c₀.t4zMove L q₁)))
      (t4zhΘ L hsq c₀ q₁ q₂ e k₀) (t4zDom L hsq c₀ q₁ q₂ e) (t4zDom L hsq c₀ q₂ q₁ (-e)) :=
  (t4zh_pb_inv (t4zhB L hsq (c₀.t4zMove L q₂)) (t4zhHι L hsq (c₀.t4zMove L q₂))
      (t4zh_ιV_diffeo L hsq c₀ q₂ q₁ (-e)) k₀).comp
    ((t4zh_Tr_locIso L hsq c₀ q₁ q₂ e).comp
      (t4zh_pb_iso (t4zhB L hsq (c₀.t4zMove L q₁)) (t4zhHι L hsq (c₀.t4zMove L q₁))
        (t4zh_ιV_diffeo L hsq c₀ q₁ q₂ e) (t4zhS L hsq (c₀.t4zMove L q₁) (saO0 _ _ _ _ _ _ _ _ _ _))))

variable {L hsq c₀ q₁ q₂ e}

/-- On `t4zDom e` the base map of the composite is `τ_e`. -/
lemma t4zh_Θ_base :
    EqOn (t4zhS L hsq (c₀.t4zMove L q₂) ∘ (t4zhG L hsq c₀ q₁ q₂ e ∘
      t4zhι L hsq (c₀.t4zMove L q₁))) (t4zTau L hsq c₀ q₁ q₂ e) (t4zDom L hsq c₀ q₁ q₂ e) := by
  intro x hx
  change t4zhS L hsq (c₀.t4zMove L q₂) (t4zhι L hsq (c₀.t4zMove L q₂)
    (t4zTau L hsq c₀ q₁ q₂ e (t4zhS L hsq (c₀.t4zMove L q₁)
      (t4zhι L hsq (c₀.t4zMove L q₁) x)))) = _
  rw [(t4zh_ιV_diffeo L hsq c₀ q₁ q₂ e).left_inv x hx]
  exact (t4zh_ιV_diffeo L hsq c₀ q₂ q₁ (-e)).left_inv _ ((t4zTau_isScDiffeoOn e).mapsTo hx)

/-- The fibre part `ξ` of a point of `ι*K`. -/
abbrev t4zhFib {c : T4gNode L} (k : pullbackSpace (t4zhP L hsq c) (t4zhι L hsq c)) :
    t4zfSF L hsq c 0 :=
  (k.1.2 : linFamDom (t4zSE L hsq c) 0 × t4zfSF L hsq c 0).2

/-- **The transitions of one splitting as local strong bundle isomorphisms**: a map `Θ` over
`τ_e` which is the identity of the blocks on the fibres is a local strong bundle isomorphism of
the pulled-back strong bundles from `t4zDom e` onto `t4zDom (-e)`. -/
theorem t4zh_same_iso
    (Θ : pullbackSpace (t4zhP L hsq (c₀.t4zMove L q₁)) (t4zhι L hsq (c₀.t4zMove L q₁)) →
      pullbackSpace (t4zhP L hsq (c₀.t4zMove L q₂)) (t4zhι L hsq (c₀.t4zMove L q₂)))
    (hΘ : ∀ k, pullbackProj _ _ k ∈ t4zDom L hsq c₀ q₁ q₂ e →
      pullbackProj _ _ (Θ k) = t4zTau L hsq c₀ q₁ q₂ e (pullbackProj _ _ k) ∧
      t4zhTo L hsq c₀ q₂ 0 (t4zhFib (Θ k)) = t4zhTo L hsq c₀ q₁ 0 (t4zhFib k)) :
    MBLocIso (t4zhPB L hsq (c₀.t4zMove L q₁)) (t4zhPB L hsq (c₀.t4zMove L q₂))
      (t4zTau L hsq c₀ q₁ q₂ e) Θ (t4zDom L hsq c₀ q₁ q₂ e) (t4zDom L hsq c₀ q₂ q₁ (-e)) := by
  let k₀ := (t4zhPB L hsq (c₀.t4zMove L q₂)).oneVal ((t4zhPB L hsq (c₀.t4zMove L q₂)).exists_one_over
    (t4zhS L hsq (c₀.t4zMove L q₂) (saO0 _ _ _ _ _ _ _ _ _ _))).choose
  refine (t4zh_Θ_locIso L hsq c₀ q₁ q₂ e k₀).congr t4zh_Θ_base fun k hk => ?_
  obtain ⟨h1, h2⟩ := hΘ k hk
  have hU : t4zhι L hsq (c₀.t4zMove L q₁) (pullbackProj _ _ k) ∈ t4zhU L hsq c₀ q₁ q₂ e :=
    (t4zh_ιV_diffeo L hsq c₀ q₁ q₂ e).mapsTo hk
  have hP : t4zhP L hsq (c₀.t4zMove L q₁) k.1.2 =
      t4zhι L hsq (c₀.t4zMove L q₁) (pullbackProj _ _ k) := k.2
  have hU' : t4zhP L hsq (c₀.t4zMove L q₂) (t4zhTr L hsq c₀ q₁ q₂ e
      k.1.2) ∈ t4zhU L hsq c₀ q₂ q₁ (-e) := by
    rw [t4zhTr_covers, hP]
    exact (t4zh_G_diffeo L hsq c₀ q₁ q₂ e).mapsTo hU
  have hG : t4zhG L hsq c₀ q₁ q₂ e (t4zhP L hsq (c₀.t4zMove L q₁)
      k.1.2) =
      t4zhP L hsq (c₀.t4zMove L q₂) (Θ k).1.2 := by
    rw [hP, (Θ k).2]
    change t4zhι L hsq (c₀.t4zMove L q₂) (t4zTau L hsq c₀ q₁ q₂ e (t4zhS L hsq (c₀.t4zMove L q₁)
      (t4zhι L hsq (c₀.t4zMove L q₁) (pullbackProj _ _ k)))) = _
    rw [(t4zh_ιV_diffeo L hsq c₀ q₁ q₂ e).left_inv _ hk]
    exact congrArg _ h1.symm
  apply Subtype.ext
  change (t4zhPbInv (t4zhS L hsq (c₀.t4zMove L q₂)) (t4zhU L hsq c₀ q₂ q₁ (-e))
    (t4zh_ιV_diffeo L hsq c₀ q₂ q₁ (-e)).right_inv k₀ (t4zhTr L hsq c₀ q₁ q₂ e
      k.1.2)).1 = _
  rw [t4zhPbInv_of _ k₀ hU']
  refine Prod.ext ?_ ?_
  · change t4zhS L hsq (c₀.t4zMove L q₂) (t4zhG L hsq c₀ q₁ q₂ e _) = pullbackProj _ _ (Θ k)
    rw [hG, (Θ k).2]
    have hm : pullbackProj _ _ (Θ k) ∈ t4zDom L hsq c₀ q₂ q₁ (-e) := by
      rw [h1]; exact (t4zTau_isScDiffeoOn e).mapsTo hk
    exact (t4zh_ιV_diffeo L hsq c₀ q₂ q₁ (-e)).left_inv _ hm
  · apply Subtype.ext
    refine Prod.ext (congrArg Subtype.val hG) ?_
    have hv := congrArg Prod.snd (t4zh_Tr_val (k := k.1.2)
      (hP ▸ hU))
    refine hv.trans (t4zhTo_injective L hsq c₀ q₂ 0 ?_)
    rw [t4zhTo_FOp]
    exact h2.symm

end Same

/-! ## 2. `T4zfSame` for the common-atlas family -/

section Fam

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) i)
    (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) hL)
      t4g_csClosed t4g_pointFinite))

-- The bundle data of the charts unfold to the pulled-back bundles of `GWMemoir.Torus4ZH2`.
set_option maxHeartbeats 1000000 in
/-- **`T4zfSame` holds for the common-atlas family**: between the nodal charts `(s, j)`,
`(s, j')` the map which is the identity of the blocks through `T` is a local strong bundle
isomorphism over the translation `τ_e`. -/
theorem t4zh_same :
    T4zfSame L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322) := by
  intro s j j' x y hxy
  obtain ⟨f⟩ := (t4zt_rel_iff x y).1 hxy
  obtain ⟨-, e, He, hη⟩ := t4z_trans_transl (L := L) (hsq := hsq) (hskew := hskew) (As := As)
    (δs := δs) (h0s := h0s) (hmonos := hmonos) (c₀ := c₀) (qs := qs) f
  have hb := t4z_blocks_of_eta L (hsq := hsq) (c₀ := c₀) (q₁ := qs j) (q₂ := qs j') hη
  have hx : x ∈ t4zDom L hsq c₀ (qs j) (qs j') e := by
    change ‖(t4zFt L hsq c₀ (qs j) (qs j') e x.down.1).2‖ < saQRad (E := E) (qs j')
    rw [← hb]
    exact y.down.2.2
  refine ⟨t4zDom L hsq c₀ (qs j) (qs j') e, t4zDom L hsq c₀ (qs j') (qs j) (-e),
    t4zTau L hsq c₀ (qs j) (qs j') e, isOpen_t4zDom _ _ _ _ _ e, hx,
    fun z hz => (t4zt_rel_iff _ _).2 (t4z_tau_iso He z hz), fun Θ hΘ => ?_⟩
  refine t4zh_same_iso Θ fun k hk => ⟨(hΘ k hk).1, Subtype.ext ?_⟩
  have h2 := congrArg (fun w => w.down.1) (hΘ k hk).2
  refine (t4zhTo_val L hsq c₀ (qs j') 0 _).trans (Eq.trans ?_ (t4zhTo_val L hsq c₀ (qs j) 0 _).symm)
  exact ((t4zfTN_val L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j' _ _).symm.trans h2).trans
    (t4zfTN_val L hsq hskew As δs h0s hmonos c₀ qs hL h322 s j _ _)

end Fam

/-! ## 3. Theorem 1.12 on `Z_{0,4}(T^{2n})` without `T4zfSame` -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "HS" => t4zh_same L hsq hskew As δs h0s hmonos c₀ qs (hLK) (hKK)

variable
  (HC : T4zFibCharts L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
    (t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
    (t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
    (t4zfT L hsq hskew As δs h0s hmonos c₀ qs
      (t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
      (t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "HT" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs HC (HS))

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (HT)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HT)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HT) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HT) k' δ' hδs

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), as
`memoir_theorem_1_12_torus4_zf` without the transitions of one splitting (now `t4zh_same`).

The hypotheses: the fibre charts over `a ≠ 0` (`HC`, satisfiable by `t4zf_fibCharts_witness`),
Gromov compactness, an orientation `o` of the canonical representative, an sc-smooth
`ev = (ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b` (`T4fSheet`).  Then bump functions and
`∂Z = ∅` hold, and there is a control pair `(n, U')` such that every admissible perturbation
inherited from `o` gives `∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zh [Fact L.Cocompact]
    (hcs : GromovCompactness (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ))
    (o : OrientationRep (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (TF) (LF) (FbZ) (PZ) (cZ)) rfl _
      (dbarFunctor_mem_fredholm (hZ)).1)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ)
      (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ) (PZ) (ιZ)
      (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_zf L hsq hskew As Gs δs h0s hmonos c₀ qs HC (HS) k' δ' hδs hcs o ho
    ev hev hm₀ hsheet

end Final

end GWMemoir
