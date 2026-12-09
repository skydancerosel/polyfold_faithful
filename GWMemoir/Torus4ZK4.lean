import GWMemoir.Torus4ZK3

/-!
# Theorem 1.12 on `Z_{0,4}(T^{2n})` with the fibre charts from families on the forms of `c₀`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), with
§3.3 (Lemma 3.17, pp. 72–74), Theorem 2.55 (p. 56) for the fibres, and §3.6 (Proposition 3.39,
p. 98) for the strong bundle `W → Z`.

For the common-atlas family `t4zFam c₀ qs` the fibres `F` of the nodal charts `(s, j)` are one
closed subspace of the blocks, through the identity of the blocks `To_j`, `Fr_j`
(`t4zhTo`, `t4zhFr`), and `To_j` carries `ρ_a` of the chart to `ρ_a` of `c₀` (`t4zh_rho_to`).
So the fibre charts of all charts of one splitting come from two families on the forms of `c₀`,
`Φ̂_s(a) : F(c₀) → F₀` and `Γ̂_s(a) : F₀ → F(c₀)`:

  `Φ_{s,j}(a) = Φ̂_s(a) ∘ To_j`,   `Γ_{s,j}(a) = Fr_j ∘ Γ̂_s(a)`.

* `T4zkFormsC`: the hypothesis on `Φ̂`, `Γ̂` (inverse identities, the section, and the classes
  `IsScFam n` near the parameter of every point isomorphic to a point of the smooth chart);
* `t4zk_forms_of`: `T4zkForms` for `Φ_{s,j}`, `Γ_{s,j}`;
* `t4zk_fibU`: the compatibility `T4zfU` with the identity of the blocks `t4zfT`: isomorphic
  points of `(s, j)`, `(s, j')` have the same `a` (`t4z_trans_transl`);
* `t4zk_fibCharts_fam`: **`T4zFibCharts … (t4zfT …)`** from `T4zkFormsC` and `T4gNodeChart`;
* `t4zk_formsC_witness`: `T4zkFormsC` holds on the family without nodal charts;
* **`memoir_theorem_1_12_torus4_zk`**: `memoir_theorem_1_12_torus4_zh` with `HC` replaced by
  `T4zkFormsC`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Fam

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) i)
    (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) hL)
      t4g_csClosed t4g_pointFinite))

local notation "ΨZ" => t4zbΨ L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
local notation "DZ" => t4zbD L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322

variable (Φh : Fin 3 → ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))
  (Γh : Fin 3 → ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos) (t4zfSF L hsq c₀))

/-- `Φ_{s,j}(a) = Φ̂_s(a) ∘ To_j`. -/
def t4zkΦF : ∀ (_ : Fin 3) (j : Fin N), ℂ → ScOperator (t4zfSF L hsq (t4zFam L c₀ qs j))
    (t4zkFS L hsq As δs h0s hmonos) :=
  fun s j a => (ScOperator.id _).comp ((Φh s a).comp (t4zhTo L hsq c₀ (qs j)))

/-- `Γ_{s,j}(a) = Fr_j ∘ Γ̂_s(a)`. -/
def t4zkΓF : ∀ (_ : Fin 3) (j : Fin N), ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos)
    (t4zfSF L hsq (t4zFam L c₀ qs j)) :=
  fun s j a => (t4zhFr L hsq c₀ (qs j)).comp ((Γh s a).comp (ScOperator.id _))

/-- **The families on the forms of `c₀`**: `Φ̂_s(a) : F(c₀) → F₀` and `Γ̂_s(a) : F₀ → F(c₀)`
with
* `ρ_a Γ̂ Φ̂ ξ = ξ` for `ρ_a ξ = ξ` and `Φ̂ ρ_a Γ̂ w = w`, at the parameters `a ≠ 0` of the points
  of the nodal charts;
* `Φ̂(a) To_j fGlue_j(a, η) = Dξ` at isomorphic objects `Ψ_{s,j}(a, η) ≅ Ψ_{sm}(z)`;
* near the parameter of every point of `(s, j)` isomorphic to a point of the smooth chart, an
  open set `B` of parameters `a ≠ 0` of points of the chart on which `Φ̂_s` and `Γ̂_s` are in the
  class `IsScFam n` for every `n`. -/
def T4zkFormsC : Prop :=
  (∀ s j (x : (ΨZ (some (s, j))).O), x.down.1.1 ≠ 0 → ∀ ξ,
    t4zhRho L hsq c₀ 0 x.down.1.1 ξ = ξ →
      t4zhRho L hsq c₀ 0 x.down.1.1 (Γh s x.down.1.1 0 (Φh s x.down.1.1 0 ξ)) = ξ) ∧
  (∀ s j (x : (ΨZ (some (s, j))).O), x.down.1.1 ≠ 0 → ∀ w,
    Φh s x.down.1.1 0 (t4zhRho L hsq c₀ 0 x.down.1.1 (Γh s x.down.1.1 0 w)) = w) ∧
  (∀ s j x z, MBRel (ΨZ) (some (s, j)) x none z →
    Φh s x.down.1.1 0 (t4zhTo L hsq c₀ (qs j) 0 (fGlue (torus4NodeJ J₀ hsq)
      (t4zFam L c₀ qs j).hsm (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1
      (t4zFam L c₀ qs j).hG x.down.1)) = torus4CR L (torusJ L J₀ hsq) Gs δs h0s hmonos z) ∧
  (∀ s j x z, MBRel (ΨZ) (some (s, j)) x none z →
    ∃ B : Set ℂ, IsOpen B ∧ x.down.1.1 ∈ B ∧
      (∀ a ∈ B, ∃ y : (ΨZ (some (s, j))).O, y.down.1.1 = a ∧ a ≠ 0) ∧
      ∀ n, IsScFam n ℂ _ _ B (Φh s) ∧ IsScFam n ℂ _ _ B (Γh s))

variable {L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 Φh Γh}

/-- **`T4zkForms` for `Φ_{s,j} = Φ̂_s ∘ To_j`, `Γ_{s,j} = Fr_j ∘ Γ̂_s`.** -/
theorem t4zk_forms_of (H : T4zkFormsC L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 Φh Γh) :
    T4zkForms L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zkΦF L hsq As δs h0s hmonos c₀ qs Φh) (t4zkΓF L hsq As δs h0s hmonos c₀ qs Γh) := by
  refine ⟨fun s j x hx ξ hξ => ?_, fun s j x hx w => ?_, fun s j x z hxz => H.2.2.1 s j x z hxz,
    fun s j x z hxz => ?_⟩
  · apply t4zhTo_injective L hsq c₀ (qs j) 0
    have hξ' : t4zhRho L hsq c₀ 0 x.down.1.1 (t4zhTo L hsq c₀ (qs j) 0 ξ) =
        t4zhTo L hsq c₀ (qs j) 0 ξ :=
      (t4zh_rho_to L hsq c₀ (qs j) 0 _ ξ).symm.trans (congrArg _ hξ)
    change t4zhTo L hsq c₀ (qs j) 0 (t4zhRho L hsq (c₀.t4zMove L (qs j)) 0 x.down.1.1
      (t4zhFr L hsq c₀ (qs j) 0 (Γh s x.down.1.1 0 (Φh s x.down.1.1 0
        (t4zhTo L hsq c₀ (qs j) 0 ξ))))) = _
    exact (t4zh_rho_to L hsq c₀ (qs j) 0 _ _).trans
      ((congrArg _ (t4zhTo_Fr L hsq c₀ (qs j) 0 _)).trans (H.1 s j x hx _ hξ'))
  · change Φh s x.down.1.1 0 (t4zhTo L hsq c₀ (qs j) 0 (t4zhRho L hsq (c₀.t4zMove L (qs j)) 0
      x.down.1.1 (t4zhFr L hsq c₀ (qs j) 0 (Γh s x.down.1.1 0 w)))) = w
    exact (congrArg (Φh s x.down.1.1 0) ((t4zh_rho_to L hsq c₀ (qs j) 0 _ _).trans
      (congrArg _ (t4zhTo_Fr L hsq c₀ (qs j) 0 _)))).trans (H.2.1 s j x hx w)
  · obtain ⟨B, hBo, hxB, hBa, hfam⟩ := H.2.2.2 s j x z hxz
    exact ⟨B, hBo, hxB, hBa, fun n => ⟨(hfam n).1.sandwich (ScOperator.id _)
      (t4zhTo L hsq c₀ (qs j)), (hfam n).2.sandwich (t4zhFr L hsq c₀ (qs j)) (ScOperator.id _)⟩⟩

/-- **(U) for the fibre charts of the common-atlas family**: isomorphic points of `(s, j)`,
`(s, j')` have the same parameter `a` (`t4z_trans_transl`), so through the identity of the blocks
`T(y) Φ⁻¹(y) Φ(x) = ρ_a Γ̂_s(a) Φ̂_s(a) To_j = To_j = T(x)` on the fibre over `x`. -/
theorem t4zk_fibU (H : T4zkFormsC L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 Φh Γh) :
    T4zfU L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zkΦ L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
        (t4zkΦF L hsq As δs h0s hmonos c₀ qs Φh))
      (t4zkΦi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) hL h322
        (t4zkΓF L hsq As δs h0s hmonos c₀ qs Γh))
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322) := by
  intro s j j' x y hxy hx v
  obtain ⟨f⟩ := (t4zt_rel_iff x y).1 hxy
  obtain ⟨hay, -⟩ := t4z_trans_transl (L := L) (hsq := hsq) (hskew := hskew) (As := As)
    (δs := δs) (h0s := h0s) (hmonos := hmonos) (c₀ := c₀) (qs := qs) f
  have hρv : t4zhRho L hsq c₀ 0 x.down.1.1 (t4zhTo L hsq c₀ (qs j) 0 v.1.down) =
      t4zhTo L hsq c₀ (qs j) 0 v.1.down :=
    (t4zh_rho_to L hsq c₀ (qs j) 0 _ _).symm.trans (congrArg _ (t4zk_rho_of_memL s j x v))
  refine ULift.ext _ _ ?_
  change t4zhTo L hsq c₀ (qs j') 0 (t4zhRho L hsq (c₀.t4zMove L (qs j')) 0 y.down.1.1
    (t4zhFr L hsq c₀ (qs j') 0 (Γh s y.down.1.1 0 (Φh s x.down.1.1 0
      (t4zhTo L hsq c₀ (qs j) 0 v.1.down))))) = t4zhTo L hsq c₀ (qs j) 0 v.1.down
  refine (t4zh_rho_to L hsq c₀ (qs j') 0 _ _).trans
    ((congrArg _ (t4zhTo_Fr L hsq c₀ (qs j') 0 _)).trans ?_)
  rw [hay]
  exact H.1 s j x hx _ hρv

/-- **`T4zFibCharts` for the common-atlas family**, with `T` the identity of the blocks: from the
chart maps `T4gNodeChart` and the families `T4zkFormsC` on the forms of `c₀`. -/
theorem t4zk_fibCharts_fam
    (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) s j)
    (H : T4zkFormsC L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 Φh Γh) :
    T4zFibCharts L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) hL h322
      (t4zfT L hsq hskew As δs h0s hmonos c₀ qs hL h322) :=
  t4zk_fibCharts HN (t4zk_forms_of H) (t4zk_fibU H)

end Fam

/-! ## Witness -/

section Witness

/-- The zero sc-operator. -/
def t4zkZero (X Y : ScBanach) : ScOperator X Y where
  lvl _ := 0
  incl_comm _ _ := by simp

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)
  (qs : Fin 0 → TorusQ L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) i)
    (t4gZPsi L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
    (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) hL)
      t4g_csClosed t4g_pointFinite))

/-- **`T4zkFormsC` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zk_formsC_witness :
    ∃ Φh Γh, T4zkFormsC L hsq hskew As Gs δs h0s hmonos c₀ qs hL h322 Φh Γh :=
  ⟨fun _ _ => t4zkZero _ _, fun _ _ => t4zkZero _ _, fun _ j => j.elim0, fun _ j => j.elim0,
    fun _ j => j.elim0, fun _ j => j.elim0⟩

end Witness

/-! ## Theorem 1.12 on `Z_{0,4}(T^{2n})` without `T4zFibCharts` -/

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

variable (Φh : Fin 3 → ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))
  (Γh : Fin 3 → ℂ → ScOperator (t4zkFS L hsq As δs h0s hmonos) (t4zfSF L hsq c₀))
  (HF : T4zkFormsC L hsq hskew As Gs δs h0s hmonos c₀ qs
    (t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs))
    (t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)) Φh Γh)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "HC" => t4zk_fibCharts_fam
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j)) HF

set_option quotPrecheck false in
local notation "HT" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) (HS))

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
`memoir_theorem_1_12_torus4_zh` with the fibre charts `T4zFibCharts` built from the chart maps
and two families of sc-operators on the forms of `c₀` (`t4zk_fibCharts_fam`).

The hypotheses: the families `Φ̂_s(a) : F(c₀) → F₀`, `Γ̂_s(a) : F₀ → F(c₀)` of `T4zkFormsC`
(satisfiable by `t4zk_formsC_witness`), Gromov compactness, an orientation `o` of the canonical
representative, an sc-smooth `ev = (ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b`
(`T4fSheet`).  Then bump functions and `∂Z = ∅` hold, and there is a control pair `(n, U')`
such that every admissible perturbation inherited from `o` gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zk [Fact L.Cocompact]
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
  memoir_theorem_1_12_torus4_zh L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) k' δ' hδs hcs o ho
    ev hev hm₀ hsheet

end Final

end GWMemoir
